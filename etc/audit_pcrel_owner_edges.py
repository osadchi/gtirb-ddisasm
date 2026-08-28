#!/usr/bin/env python3
"""Resolve ownerless PCREL code targets from analyzer block flow edges."""

import argparse
import bisect
import csv
import json
import mmap
import struct
from pathlib import Path


CODE_KINDS = {"call", "jump", "jcc8", "jcc32"}


def load_runtime_functions(path):
    with path.open("rb") as stream:
        data = mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ)
        pe = struct.unpack_from("<I", data, 0x3C)[0]
        optional = pe + 24
        if data[pe:pe + 4] != b"PE\0\0" or struct.unpack_from("<H", data, optional)[0] != 0x20B:
            raise RuntimeError("expected PE32+")
        image_base = struct.unpack_from("<Q", data, optional + 24)[0]
        directory_count = struct.unpack_from("<I", data, optional + 108)[0]
        if directory_count <= 3:
            return []
        pdata_rva, pdata_size = struct.unpack_from("<II", data, optional + 112 + 3 * 8)
        section_count = struct.unpack_from("<H", data, pe + 6)[0]
        optional_size = struct.unpack_from("<H", data, pe + 20)[0]
        section_table = optional + optional_size
        pdata_offset = None
        for index in range(section_count):
            row = section_table + index * 40
            virtual_size, rva, raw_size, raw_offset = struct.unpack_from("<IIII", data, row + 8)
            if rva <= pdata_rva and pdata_rva + pdata_size <= rva + max(virtual_size, raw_size):
                pdata_offset = raw_offset + pdata_rva - rva
                break
        if pdata_offset is None:
            raise RuntimeError("exception directory is unmapped")
        ranges = []
        for offset in range(pdata_offset, pdata_offset + pdata_size - 11, 12):
            begin, end, unwind = struct.unpack_from("<III", data, offset)
            if begin and begin < end:
                ranges.append((image_base + begin, image_base + end, image_base + unwind))
        data.close()
    ranges.sort()
    return ranges


def header(stream):
    return {
        name: index
        for index, name in enumerate(
            stream.readline().rstrip(b"\r\n").lstrip(b"# ").split(b"\t")
        )
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--facts", required=True, type=Path)
    parser.add_argument("--exe", required=True, type=Path)
    parser.add_argument("--instructions", required=True, type=Path)
    parser.add_argument("--blocks", required=True, type=Path)
    parser.add_argument("--ledger", required=True, type=Path)
    parser.add_argument("--summary", required=True, type=Path)
    args = parser.parse_args()
    if args.ledger.exists() or args.summary.exists():
        raise RuntimeError("refuse overwrite")

    facts = []
    with args.facts.open("r", encoding="ascii", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            if row["kind"] in CODE_KINDS and int(row["owner"], 0) == 0:
                facts.append(
                    {
                        "source": int(row["source"], 0),
                        "target": int(row["target"], 0),
                        "kind": row["kind"],
                        "opcode": row["opcode"],
                    }
                )
    requested = sorted(
        {item["source"] for item in facts} | {item["target"] for item in facts}
    )
    instruction_owners = {}
    with args.instructions.open("rb") as stream:
        h = header(stream)
        va_i, owner_i = h[b"va"], h[b"function_entry"]
        for line in stream:
            row = line.rstrip(b"\r\n").split(b"\t")
            try:
                address = int(row[va_i], 0)
            except (ValueError, IndexError):
                continue
            index = bisect.bisect_left(requested, address)
            if index == len(requested) or requested[index] != address:
                continue
            try:
                owner = int(row[owner_i], 0) if row[owner_i] else 0
            except (ValueError, IndexError):
                owner = 0
            old = instruction_owners.get(address)
            if old is None:
                instruction_owners[address] = owner
            elif old != owner:
                instruction_owners[address] = -1

    containing = {address: [] for address in requested}
    edges = set()
    targets = {item["target"] for item in facts}
    with args.blocks.open("rb") as stream:
        h = header(stream)
        start_i, end_i, owner_i, flow_i = (
            h[b"start_va"], h[b"end_va"], h[b"function_entry"], h[b"flow_dests"]
        )
        for line in stream:
            row = line.rstrip(b"\r\n").split(b"\t")
            try:
                begin, end = int(row[start_i], 0), int(row[end_i], 0)
                owner = int(row[owner_i], 0) if row[owner_i] else 0
            except (ValueError, IndexError):
                continue
            low = bisect.bisect_left(requested, begin)
            high = bisect.bisect_left(requested, end)
            for index in range(low, high):
                containing[requested[index]].append((begin, end, owner))
            if flow_i >= len(row) or not row[flow_i]:
                continue
            for destination in row[flow_i].split(b";"):
                fields = destination.split(b":", 1)
                if len(fields) != 2:
                    continue
                flow_type = fields[1].upper()
                if (b"JUMP" not in flow_type and b"FALL_THROUGH" not in flow_type) \
                   or b"CALL" in flow_type:
                    continue
                try:
                    target = int(fields[0], 0)
                except ValueError:
                    continue
                if target in targets:
                    edges.add((begin, target))

    def unique_owner(address):
        owners = {owner for _, _, owner in containing.get(address, ()) if owner}
        direct = instruction_owners.get(address, 0)
        if direct > 0:
            owners.add(direct)
        return next(iter(owners)) if len(owners) == 1 else 0

    resolved = unresolved = 0
    reasons = {}
    rows = []
    runtime_functions = load_runtime_functions(args.exe)
    runtime_starts = [begin for begin, _, _ in runtime_functions]

    def runtime_owners(address):
        result = set()
        index = bisect.bisect_right(runtime_starts, address) - 1
        while index >= 0 and runtime_functions[index][0] <= address:
            begin, end, _ = runtime_functions[index]
            if address < end:
                result.add(begin)
            if index == 0 or runtime_functions[index - 1][1] <= address:
                break
            index -= 1
        return result

    pdata_counts = {
        "same_unique_owner": 0,
        "different_or_ambiguous_owners": 0,
        "source_or_target_missing_pdata": 0,
    }
    production_counts = {
        "runtime_target_owner": 0,
        "explicit_ownerless_exact_component": 0,
        "unresolved": 0,
    }
    for item in facts:
        source, target = item["source"], item["target"]
        target_owner = unique_owner(target)
        source_blocks = containing.get(source, [])
        exact_edges = [block for block in source_blocks if (block[0], target) in edges]
        edge_owners = {block[2] for block in exact_edges if block[2]}
        source_instruction_owner = instruction_owners.get(source, 0)
        source_pdata = runtime_owners(source)
        target_pdata = runtime_owners(target)
        if len(source_pdata) == 1 and source_pdata == target_pdata:
            pdata_counts["same_unique_owner"] += 1
            pdata_owner = next(iter(source_pdata))
        elif source_pdata and target_pdata:
            pdata_counts["different_or_ambiguous_owners"] += 1
            pdata_owner = 0
        else:
            pdata_counts["source_or_target_missing_pdata"] += 1
            pdata_owner = 0
        if len(target_pdata) == 1:
            production_class = "runtime_target_owner"
        elif (
            not source_pdata
            and not target_pdata
            and exact_edges
            and source in instruction_owners
            and target in instruction_owners
            and instruction_owners[source] == 0
            and instruction_owners[target] == 0
            and not edge_owners
        ):
            production_class = "explicit_ownerless_exact_component"
        else:
            production_class = "unresolved"
        production_counts[production_class] += 1
        owner = target_owner
        evidence = "target_owner" if owner else ""
        if not owner and len(edge_owners) == 1:
            candidate = next(iter(edge_owners))
            if source_instruction_owner in (0, candidate):
                owner = candidate
                evidence = "exact_flow_edge_source_block_owner"
        if owner:
            resolved += 1
            reason = "resolved"
        else:
            unresolved += 1
            if not exact_edges:
                reason = "missing_exact_flow_edge"
            elif not edge_owners:
                reason = "exact_edge_source_block_owner_missing"
            elif len(edge_owners) != 1:
                reason = "exact_edge_source_owner_ambiguous"
            else:
                reason = "instruction_block_owner_conflict"
            reasons[reason] = reasons.get(reason, 0) + 1
        rows.append(
            {
                **item,
                "owner": owner,
                "evidence": evidence,
                "source_instruction_owner": source_instruction_owner,
                "source_blocks": source_blocks,
                "exact_edge_blocks": exact_edges,
                "reason": reason,
                "source_pdata": source_pdata,
                "target_pdata": target_pdata,
                "pdata_owner": pdata_owner,
                "production_class": production_class,
            }
        )

    with args.ledger.open("x", encoding="ascii", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            ("source", "target", "kind", "opcode", "owner", "evidence",
             "source_instruction_owner", "source_blocks", "exact_edge_blocks",
             "source_pdata", "target_pdata", "pdata_owner",
             "production_class", "reason")
        )
        for row in rows:
            writer.writerow(
                (f"0x{row['source']:X}", f"0x{row['target']:X}", row["kind"],
                 row["opcode"], f"0x{row['owner']:X}" if row["owner"] else "none",
                 row["evidence"],
                 f"0x{row['source_instruction_owner']:X}"
                 if row["source_instruction_owner"] > 0 else "none",
                 ";".join(f"0x{x:X}:0x{y:X}:0x{o:X}" for x, y, o in row["source_blocks"]),
                 ";".join(f"0x{x:X}:0x{y:X}:0x{o:X}" for x, y, o in row["exact_edge_blocks"]),
                 ";".join(f"0x{x:X}" for x in sorted(row["source_pdata"])),
                 ";".join(f"0x{x:X}" for x in sorted(row["target_pdata"])),
                 f"0x{row['pdata_owner']:X}" if row["pdata_owner"] else "none",
                 row["production_class"],
                 row["reason"])
            )
    summary = {
        "input_ownerless": len(facts),
        "resolved": resolved,
        "unresolved": unresolved,
        "unresolved_reasons": reasons,
        "pdata": pdata_counts,
        "runtime_function_count": len(runtime_functions),
        "production_resolution": production_counts,
        "ledger": str(args.ledger),
    }
    args.summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
