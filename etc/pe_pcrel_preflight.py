#!/usr/bin/env python3
"""Offline, read-only preflight for analyzer-derived PE64 PC-relative facts.

The production transform performs the same checks after Souffle.  This tool is
deliberately independent of a full DDisasm run: it reads the original PE, raw
analyzer TSVs and an already saved GTIRB, reports every failure class for every
candidate, and never changes any input.
"""

from __future__ import annotations

import argparse
import bisect
import csv
import hashlib
import json
import mmap
import struct
import time
from array import array
from collections import Counter
from pathlib import Path

import gtirb


KIND_DATA = 0
KIND_CALL = 1
KIND_JUMP = 2
KIND_JCC8 = 3
KIND_JCC32 = 4
KIND_NAMES = ("data", "call", "jump", "jcc8", "jcc32")


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(8 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest().upper()


def parse_header(line: bytes) -> dict[bytes, int]:
    return {
        name: index
        for index, name in enumerate(line.rstrip(b"\r\n").lstrip(b"# ").split(b"\t"))
    }


class PeImage:
    def __init__(self, path: Path):
        self.stream = path.open("rb")
        self.data = mmap.mmap(self.stream.fileno(), 0, access=mmap.ACCESS_READ)
        pe = struct.unpack_from("<I", self.data, 0x3C)[0]
        if self.data[pe:pe + 4] != b"PE\0\0":
            raise RuntimeError("input is not a PE image")
        section_count = struct.unpack_from("<H", self.data, pe + 6)[0]
        optional_size = struct.unpack_from("<H", self.data, pe + 20)[0]
        optional = pe + 24
        if struct.unpack_from("<H", self.data, optional)[0] != 0x20B:
            raise RuntimeError("input is not PE32+")
        self.image_base = struct.unpack_from("<Q", self.data, optional + 24)[0]
        section_table = optional + optional_size
        self.sections: list[tuple[int, int, int, int, bool]] = []
        for index in range(section_count):
            row = section_table + 40 * index
            virtual_size, rva, raw_size, raw_offset = struct.unpack_from(
                "<IIII", self.data, row + 8
            )
            characteristics = struct.unpack_from("<I", self.data, row + 36)[0]
            extent = max(virtual_size, raw_size)
            self.sections.append(
                (
                    self.image_base + rva,
                    self.image_base + rva + extent,
                    raw_offset,
                    raw_size,
                    bool(characteristics & 0x20000000),
                )
            )
        self.starts = [item[0] for item in self.sections]

    def read(self, va: int, size: int) -> bytes | None:
        index = bisect.bisect_right(self.starts, va) - 1
        if index < 0:
            return None
        begin, end, raw_offset, raw_size, _ = self.sections[index]
        if va < begin or va + size > end or va - begin + size > raw_size:
            return None
        offset = raw_offset + va - begin
        return self.data[offset:offset + size]

    def executable(self, va: int, size: int) -> bool:
        index = bisect.bisect_right(self.starts, va) - 1
        if index < 0:
            return False
        begin, end, _, _, executable = self.sections[index]
        return executable and begin <= va and va + size <= end

    def close(self) -> None:
        self.data.close()
        self.stream.close()


class RangeIndex:
    def __init__(self, pairs: list[tuple[int, int]]):
        ordered = sorted(pairs)
        self.starts = array("Q", (begin for begin, _ in ordered))
        self.ends = array("Q", (end for _, end in ordered))
        self.prefix = array("Q")
        maximum = 0
        for end in self.ends:
            maximum = max(maximum, end)
            self.prefix.append(maximum)

    def containing_count(self, begin: int, end: int) -> int:
        high = bisect.bisect_right(self.starts, begin)
        count = 0
        index = high - 1
        while index >= 0 and self.prefix[index] >= end:
            if self.starts[index] <= begin and self.ends[index] >= end:
                count += 1
            index -= 1
        return count

    def exact_count(self, begin: int, end: int | None = None) -> int:
        low = bisect.bisect_left(self.starts, begin)
        high = bisect.bisect_right(self.starts, begin)
        if end is None:
            return high - low
        return sum(self.ends[index] == end for index in range(low, high))

    def overlap_count(self, begin: int, end: int) -> int:
        high = bisect.bisect_left(self.starts, end)
        low = bisect.bisect_right(self.prefix, begin, 0, high)
        return high - low


class Candidates:
    def __init__(self):
        self.source = array("Q")
        self.size = array("B")
        self.operand = array("Q")
        self.width = array("B")
        self.target = array("Q")
        self.kind = array("B")
        self.opcode = array("B")
        self.target_size = array("B")
        self.owner = array("Q")

    def append(
        self,
        source: int,
        size: int,
        operand: int,
        width: int,
        target: int,
        kind: int,
        opcode: int,
        target_size: int = 0,
        owner: int = 0,
    ) -> None:
        self.source.append(source)
        self.size.append(size)
        self.operand.append(operand)
        self.width.append(width)
        self.target.append(target)
        self.kind.append(kind)
        self.opcode.append(opcode)
        self.target_size.append(target_size)
        self.owner.append(owner)

    def __len__(self) -> int:
        return len(self.source)


def write_facts(path: Path, facts: Candidates) -> None:
    with path.open("x", encoding="ascii", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            ("source", "size", "operand", "width", "target", "kind", "opcode", "target_size", "owner")
        )
        for index in range(len(facts)):
            writer.writerow(
                (
                    f"0x{facts.source[index]:X}",
                    facts.size[index],
                    f"0x{facts.operand[index]:X}",
                    facts.width[index],
                    f"0x{facts.target[index]:X}",
                    KIND_NAMES[facts.kind[index]],
                    f"0x{facts.opcode[index]:X}",
                    facts.target_size[index],
                    f"0x{facts.owner[index]:X}",
                )
            )


def read_facts(path: Path) -> Candidates:
    facts = Candidates()
    name_to_kind = {name: index for index, name in enumerate(KIND_NAMES)}
    with path.open("r", encoding="ascii", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            facts.append(
                int(row["source"], 0),
                int(row["size"], 0),
                int(row["operand"], 0),
                int(row["width"], 0),
                int(row["target"], 0),
                name_to_kind[row["kind"]],
                int(row["opcode"], 0),
                int(row["target_size"], 0),
                int(row["owner"], 0),
            )
    return facts


def parse_xrefs(path: Path):
    facts = Candidates()
    raw_count = conditional_count = jne_count = 0
    conflicts: list[tuple[int, int, str]] = []
    previous_source = -1
    group: dict[tuple[int, int], tuple[int, int, int]] = {}
    with path.open("rb") as stream:
        header = parse_header(stream.readline())
        indices = {
            name: header[name]
            for name in (
                b"from_va",
                b"to_va",
                b"ref_type",
                b"from_kind",
                b"instr_size",
                b"instr_bytes",
            )
        }
        for line in stream:
            if not line.strip():
                continue
            row = line.rstrip(b"\r\n").split(b"\t")
            try:
                if row[indices[b"from_kind"]] != b"code":
                    continue
                source = int(row[indices[b"from_va"]], 0)
                target = int(row[indices[b"to_va"]], 0)
                ref_type = row[indices[b"ref_type"]].upper()
                size = int(row[indices[b"instr_size"]], 0)
                encoded = bytes.fromhex(row[indices[b"instr_bytes"]].decode("ascii"))
            except (IndexError, ValueError, UnicodeError):
                continue
            if source < previous_source:
                raise RuntimeError("xref input is not sorted by source VA")
            if source != previous_source:
                group.clear()
                previous_source = source

            candidate = None
            if 4 <= size <= 15 and len(encoded) == size:
                displacement = target - (source + size)
                if -(1 << 31) <= displacement <= (1 << 31) - 1:
                    wanted = displacement & 0xFFFFFFFF
                    matches = [
                        offset
                        for offset in range(size - 3)
                        if int.from_bytes(encoded[offset:offset + 4], "little") == wanted
                    ]
                    if len(matches) == 1:
                        offset = matches[0]
                        kind = KIND_DATA
                        opcode = encoded[1] if size == 6 and encoded[0] == 0x0F else encoded[0]
                        if b"CALL" in ref_type and size == 5 and offset == 1 and encoded[0] == 0xE8:
                            kind = KIND_CALL
                        elif b"JUMP" in ref_type:
                            if (
                                size == 6
                                and offset == 2
                                and encoded[0] == 0x0F
                                and 0x80 <= encoded[1] <= 0x8F
                            ):
                                kind = KIND_JCC32
                            elif size == 5 and offset == 1 and encoded[0] == 0xE9:
                                kind = KIND_JUMP
                        candidate = (source + offset, 4, kind, opcode)
            if (
                size == 2
                and len(encoded) == 2
                and b"JUMP" in ref_type
                and 0x70 <= encoded[0] <= 0x7F
                and -(1 << 7) <= target - (source + 2) <= (1 << 7) - 1
                and encoded[1] == ((target - (source + 2)) & 0xFF)
            ):
                candidate = (source + 1, 1, KIND_JCC8, encoded[0])
            if candidate is None:
                continue

            operand, width, kind, opcode = candidate
            raw_count += 1
            conditional_count += kind in (KIND_JCC8, KIND_JCC32)
            jne_count += (kind == KIND_JCC8 and opcode == 0x75) or (
                kind == KIND_JCC32 and opcode == 0x85
            )
            key = (operand, kind)
            value = (source, size, target)
            if key in group:
                if group[key] != value:
                    conflicts.append((source, operand, "ambiguous_operand_target"))
                continue
            group[key] = value
            facts.append(source, size, operand, width, target, kind, opcode)
    return facts, raw_count, conditional_count, jne_count, conflicts


def load_instruction_evidence(path: Path, facts: Candidates):
    requested = set(facts.source)
    requested.update(
        facts.target[index]
        for index in range(len(facts))
        if facts.kind[index] in (KIND_CALL, KIND_JUMP, KIND_JCC8, KIND_JCC32)
    )
    evidence: dict[int, tuple[int, int]] = {}
    function_entries: set[int] = set()
    with path.open("rb") as stream:
        header = parse_header(stream.readline())
        va_i, size_i, function_i = (
            header[b"va"],
            header[b"size"],
            header[b"function_entry"],
        )
        for line in stream:
            row = line.rstrip(b"\r\n").split(b"\t")
            try:
                va, size = int(row[va_i], 0), int(row[size_i], 0)
                owner = int(row[function_i], 0) if row[function_i] else 0
            except (IndexError, ValueError):
                continue
            if owner:
                function_entries.add(owner)
            if va in requested:
                old = evidence.get(va)
                value = (size, owner)
                if old is None:
                    evidence[va] = value
                elif old != value:
                    evidence[va] = (0, 0)
    return evidence, function_entries, requested


class BlockOwnerIndex:
    def __init__(self, rows: list[tuple[int, int, int]]):
        ordered = sorted(set(rows))
        self.starts = array("Q", (begin for begin, _, _ in ordered))
        self.ends = array("Q", (end for _, end, _ in ordered))
        self.owners = array("Q", (owner for _, _, owner in ordered))
        self.prefix = array("Q")
        maximum = 0
        for end in self.ends:
            maximum = max(maximum, end)
            self.prefix.append(maximum)

    def find(self, address: int) -> tuple[int, int] | None:
        high = bisect.bisect_right(self.starts, address)
        owner = size = None
        index = high - 1
        while index >= 0 and self.prefix[index] > address:
            if self.starts[index] <= address < self.ends[index]:
                candidate = self.owners[index]
                if owner is not None and owner != candidate:
                    return None
                owner = candidate
                size = self.ends[index] - self.starts[index]
            index -= 1
        return None if owner is None else (int(size), int(owner))


def load_block_owners(path: Path, requested: set[int]):
    del requested
    rows: list[tuple[int, int, int]] = []
    with path.open("rb") as stream:
        header = parse_header(stream.readline())
        va_i, size_i, owner_i = (
            header[b"start_va"],
            header[b"size"],
            header[b"function_entry"],
        )
        for line in stream:
            row = line.rstrip(b"\r\n").split(b"\t")
            try:
                va = int(row[va_i], 0)
                size = int(row[size_i], 0)
                owner = int(row[owner_i], 0)
            except (IndexError, ValueError):
                continue
            if size and owner:
                rows.append((va, va + size, owner))
    return BlockOwnerIndex(rows)


def symbol_address(symbol) -> int | None:
    if symbol is None:
        return None
    referent = symbol.referent
    if (
        referent is not None
        and hasattr(referent, "address")
        and referent.address is not None
    ):
        return int(referent.address) + (referent.size if symbol.at_end else 0)
    return None if symbol.value is None else int(symbol.value)


def load_gtirb(path: Path, facts: Candidates):
    ir = gtirb.IR.load_protobuf(str(path))
    if len(ir.modules) != 1:
        raise RuntimeError(f"expected one module in saved GTIRB, got {len(ir.modules)}")
    module = next(iter(ir.modules))
    code: list[tuple[int, int]] = []
    data: list[tuple[int, int]] = []
    intervals: list[tuple[int, int]] = []
    for section in module.sections:
        for interval in section.byte_intervals:
            if interval.address is None:
                continue
            begin = int(interval.address)
            intervals.append((begin, begin + interval.size))
            for block in interval.blocks:
                if block.address is None or block.size <= 0:
                    continue
                pair = (int(block.address), int(block.address) + block.size)
                if isinstance(block, gtirb.CodeBlock):
                    code.append(pair)
                elif isinstance(block, gtirb.DataBlock):
                    data.append(pair)

    if any(
        facts.operand[index] < facts.operand[index - 1]
        for index in range(1, len(facts))
    ):
        raise RuntimeError("fact cache operands are not sorted")
    expression_state = array("B", [0]) * len(facts)
    sizes = module.aux_data.get("symbolicExpressionSizes")
    size_data = sizes.data if sizes else {}
    pcrel = gtirb.SymbolicExpression.Attribute.PCREL
    for section in module.sections:
        for interval in section.byte_intervals:
            if interval.address is None:
                continue
            base = int(interval.address)
            for offset, expression in interval.symbolic_expressions.items():
                operand = base + offset
                index = bisect.bisect_left(facts.operand, operand)
                if index == len(facts) or facts.operand[index] != operand:
                    continue
                state = 1
                if isinstance(expression, gtirb.SymAddrConst):
                    address = symbol_address(expression.symbol)
                    target = None if address is None else address + expression.offset
                    width = size_data.get(gtirb.Offset(interval, offset))
                    referent = expression.symbol.referent
                    code_target = facts.kind[index] in (
                        KIND_CALL,
                        KIND_JUMP,
                        KIND_JCC8,
                        KIND_JCC32,
                    )
                    correct = (
                        target == facts.target[index]
                        and pcrel in expression.attributes
                        and width == facts.width[index]
                        and not expression.symbol.at_end
                        and isinstance(referent, (gtirb.CodeBlock, gtirb.DataBlock))
                    )
                    if code_target:
                        correct = (
                            correct
                            and isinstance(referent, gtirb.CodeBlock)
                            and referent.address is not None
                            and int(referent.address) == facts.target[index]
                            and expression.offset == 0
                        )
                    if correct:
                        state = 2
                expression_state[index] = state
    image_base = int(module.preferred_addr)
    valid_image_base = any(
        symbol.name == "__ImageBase" and symbol_address(symbol) == image_base
        for symbol in module.symbols
    )
    first_mapped = min((begin for begin, _ in intervals), default=image_base)
    header_anchor_range = (
        (image_base, first_mapped) if valid_image_base else None
    )
    return (
        RangeIndex(code),
        RangeIndex(data),
        RangeIndex(intervals),
        expression_state,
        header_anchor_range,
    )


def can_materialize(index: RangeIndex, address: int, size: int, split: bool) -> bool:
    exact = index.exact_count(address)
    if exact > 1:
        return False
    if exact == 1:
        return index.containing_count(address, address + size) == 1
    containing = index.containing_count(address, address + size)
    if containing > 1:
        return False
    if containing == 1:
        return True
    return True


def write_ledger(path: Path, failures) -> None:
    with path.open("x", encoding="ascii", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            ("source", "size", "operand", "width", "target", "owner", "failure_class")
        )
        for source, size, operand, width, target, owner, failure in failures:
            writer.writerow(
                (
                    f"0x{source:X}",
                    size,
                    f"0x{operand:X}",
                    width,
                    f"0x{target:X}",
                    owner,
                    failure,
                )
            )


def input_record(path: Path) -> dict:
    return {"path": str(path), "size": path.stat().st_size, "sha256": sha256(path)}


def raw_phase(args) -> dict:
    started = time.time()
    facts, raw_count, conditional_count, jne_count, conflicts = parse_xrefs(args.xrefs)
    parsed_xrefs = time.time()
    for name, wanted, actual in (
        ("pcrel", args.expect_pcrel, raw_count),
        ("conditional", args.expect_conditional, conditional_count),
        ("jne", args.expect_jne, jne_count),
    ):
        if wanted is not None and wanted != actual:
            conflicts.append((0, 0, f"{name}_count_mismatch:{wanted}:{actual}"))
    instruction_evidence, function_entries, requested = load_instruction_evidence(
        args.instructions, facts
    )
    block_owners = load_block_owners(args.code_blocks, requested)
    loaded_analyzer = time.time()
    pe = PeImage(args.exe)
    failures: list[tuple[int, int, int, int, int, str, str]] = []
    counts = Counter()
    for source, operand, failure in conflicts:
        failures.append((source, 0, operand, 0, 0, "none", failure))
        counts[failure.split(":", 1)[0]] += 1
    for index in range(len(facts)):
        source = facts.source[index]
        size = facts.size[index]
        operand = facts.operand[index]
        width = facts.width[index]
        target = facts.target[index]
        kind = facts.kind[index]
        code_target = kind in (KIND_CALL, KIND_JUMP, KIND_JCC8, KIND_JCC32)
        source_info = instruction_evidence.get(source)
        target_info = instruction_evidence.get(target)
        target_block = block_owners.find(target)
        source_block = block_owners.find(source)
        owner = target_info[1] if target_info and target_info[1] else 0
        if not owner and target_block and target_block[1]:
            owner = target_block[1]
        if (
            not owner
            and source_info
            and source_info[1]
            and source_block
            and source_block[1] == source_info[1]
        ):
            # The xref is itself the analyzer edge.  Matching instruction and
            # block owners proves that an ownerless target is an internal
            # branch of the source function.
            owner = source_info[1]
        facts.target_size[index] = target_info[0] if target_info else 0
        facts.owner[index] = owner
        classes: list[str] = []
        if source_info is None or source_info[0] != size:
            classes.append("source_instruction_boundary_conflict")
        raw = pe.read(source, size)
        if raw is None:
            classes.append("source_unmapped_in_pe")
        else:
            displacement = target - (source + size)
            actual = raw[operand - source:operand - source + width]
            wanted = displacement & ((1 << (8 * width)) - 1)
            if len(actual) != width or int.from_bytes(actual, "little") != wanted:
                classes.append("encoded_target_mismatch")
        if not pe.executable(source, size):
            classes.append("source_not_executable")
        if code_target:
            if target_info is None or target_info[0] == 0:
                classes.append("target_missing_instruction_boundary")
            elif not pe.executable(target, target_info[0]):
                classes.append("target_not_executable")
            if not owner:
                classes.append("target_missing_unique_owner")
            elif owner and owner not in function_entries:
                classes.append("target_owner_function_missing")
        for failure in classes:
            counts[failure] += 1
            failures.append(
                (
                    source,
                    size,
                    operand,
                    width,
                    target,
                    f"0x{owner:X}" if owner else "none",
                    failure,
                )
            )
    pe.close()
    write_facts(args.facts_cache, facts)
    write_ledger(args.ledger, failures)
    finished = time.time()
    return {
        "phase": "raw",
        "inputs": {
            "exe": input_record(args.exe),
            "xrefs": input_record(args.xrefs),
            "instructions": input_record(args.instructions),
            "code_blocks": input_record(args.code_blocks),
        },
        "raw_pcrel": raw_count,
        "unique_pcrel": len(facts),
        "raw_conditional": conditional_count,
        "raw_jne": jne_count,
        "failure_records": len(failures),
        "failure_classes": dict(sorted(counts.items())),
        "unresolved": len(failures),
        "facts_cache": input_record(args.facts_cache),
        "ledger": str(args.ledger),
        "timing_seconds": {
            "xrefs": round(parsed_xrefs - started, 3),
            "analyzer": round(loaded_analyzer - parsed_xrefs, 3),
            "validate_write_hash": round(finished - loaded_analyzer, 3),
            "total": round(finished - started, 3),
        },
    }


def geometry_phase(args) -> dict:
    started = time.time()
    facts = read_facts(args.facts_cache)
    loaded_facts = time.time()
    code, data, intervals, expressions, header_anchor_range = load_gtirb(
        args.gtirb, facts
    )
    loaded_gtirb = time.time()
    failures: list[tuple[int, int, int, int, int, str, str]] = []
    counts = Counter()
    expression_counts = Counter()
    for index in range(len(facts)):
        source = facts.source[index]
        size = facts.size[index]
        operand = facts.operand[index]
        width = facts.width[index]
        target = facts.target[index]
        kind = facts.kind[index]
        code_target = kind in (KIND_CALL, KIND_JUMP, KIND_JCC8, KIND_JCC32)
        classes: list[str] = []
        if intervals.containing_count(operand, operand + width) != 1:
            classes.append("operand_interval_invalid")
        if not can_materialize(code, source, size, False):
            classes.append("source_span_not_materializable")
        if code_target:
            target_size = facts.target_size[index]
            if target_size == 0:
                classes.append("target_missing_instruction_boundary")
            elif not can_materialize(code, target, target_size, True):
                classes.append("target_span_not_materializable")
        else:
            anchorable = (
                data.containing_count(target, target + 1) == 1
                or code.containing_count(target, target + 1) == 1
                or (
                    header_anchor_range is not None
                    and header_anchor_range[0] <= target
                    and target < header_anchor_range[1]
                )
            )
            if not anchorable:
                classes.append("target_anchor_not_materializable")
        expression_counts[{0: "create", 1: "replace", 2: "correct"}[expressions[index]]] += 1
        for failure in classes:
            counts[failure] += 1
            owner = facts.owner[index]
            failures.append(
                (
                    source,
                    size,
                    operand,
                    width,
                    target,
                    f"0x{owner:X}" if owner else "none",
                    failure,
                )
            )
    write_ledger(args.ledger, failures)
    finished = time.time()
    return {
        "phase": "geometry",
        "inputs": {
            "facts_cache": input_record(args.facts_cache),
            "gtirb": input_record(args.gtirb),
        },
        "unique_pcrel": len(facts),
        "expression_plan": dict(sorted(expression_counts.items())),
        "failure_records": len(failures),
        "failure_classes": dict(sorted(counts.items())),
        "unresolved": len(failures),
        "ledger": str(args.ledger),
        "timing_seconds": {
            "facts": round(loaded_facts - started, 3),
            "gtirb": round(loaded_gtirb - loaded_facts, 3),
            "validate_write_hash": round(finished - loaded_gtirb, 3),
            "total": round(finished - started, 3),
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", required=True, choices=("raw", "geometry"))
    parser.add_argument("--exe", type=Path)
    parser.add_argument("--xrefs", type=Path)
    parser.add_argument("--instructions", type=Path)
    parser.add_argument("--code-blocks", type=Path)
    parser.add_argument("--gtirb", type=Path)
    parser.add_argument("--facts-cache", required=True, type=Path)
    parser.add_argument("--ledger", required=True, type=Path)
    parser.add_argument("--summary", required=True, type=Path)
    parser.add_argument("--expect-pcrel", type=int)
    parser.add_argument("--expect-conditional", type=int)
    parser.add_argument("--expect-jne", type=int)
    args = parser.parse_args()
    required = (
        (args.exe, args.xrefs, args.instructions, args.code_blocks)
        if args.phase == "raw"
        else (args.facts_cache, args.gtirb)
    )
    if any(path is None or not path.is_file() for path in required):
        raise RuntimeError(f"missing {args.phase} preflight input")
    outputs = (args.facts_cache, args.ledger, args.summary) if args.phase == "raw" else (args.ledger, args.summary)
    if any(path.exists() for path in outputs):
        raise RuntimeError("refuse to overwrite preflight output")
    result = raw_phase(args) if args.phase == "raw" else geometry_phase(args)
    args.summary.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
    if result["unresolved"]:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
