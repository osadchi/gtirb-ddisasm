#!/usr/bin/env python3
"""Replay immutable analyzer code/data repair unions for saved PCREL failures."""

import argparse
import bisect
import hashlib
import json
import re
from pathlib import Path


EXPECTED_JSON = "4D9EA8FA6120458C0383634FC42F18EC17041E834F474C05E2405DE2D69E6E6A"
CODE_RE = re.compile(r"code\s+0x([0-9a-f]+):([0-9]+)", re.I)
TARGET_CODE_RE = re.compile(r"target code\s+0x([0-9a-f]+):([0-9]+)", re.I)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest().upper()


def header(stream):
    return {
        name: index
        for index, name in enumerate(
            stream.readline().rstrip(b"\r\n").lstrip(b"# ").split(b"\t")
        )
    }


def covers(spans, begin, end):
    cursor = begin
    for span_begin, span_end in sorted(spans):
        if span_end <= cursor or span_begin >= end:
            continue
        if span_begin > cursor:
            return False
        cursor = max(cursor, span_end)
        if cursor >= end:
            return True
    return cursor >= end


def overlaps(left, right):
    return left[0] < right[1] and right[0] < left[1]


def select_code_spans(spans, stale_begin, stale_end, candidate_begin,
                      candidate_end):
    starts = [span[0] for span in spans]
    index = bisect.bisect_left(starts, stale_begin)
    if index:
        index -= 1
    selected = []
    has_candidate = False
    while index < len(spans) and spans[index][0] < stale_end:
        span = spans[index]
        index += 1
        if span[1] <= stale_begin:
            continue
        if selected and span[0] < selected[-1][1]:
            return []
        has_candidate |= span[0] == candidate_begin and span[1] >= candidate_end
        selected.append(span)
    return selected if has_candidate else []


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit", required=True, type=Path)
    parser.add_argument("--instructions", required=True, type=Path)
    parser.add_argument("--blocks", required=True, type=Path)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if sha(args.audit) != EXPECTED_JSON:
        raise RuntimeError("audit SHA drift")

    records = json.loads(args.audit.read_text())["records"]
    demands = {}
    for item in records:
        record_type = item["record_type"]
        cls = item["universal_class"]
        reuse = cls == "PERSISTED_EXACT_INSTRUCTION_PROJECTION_GAP"
        if record_type == "exact_pe_rva_target":
            address = int(item["target"], 0)
            size = int(item["analyzer_block"].split(":", 1)[1].split()[0])
            stale_matches = TARGET_CODE_RE.findall(
                item["cached_generated_geometry"]
            )
        elif cls in {
            "SOURCE_EXACT_BLOCK_TRUNCATED_INTO_DATA",
            "MISALIGNED_SOURCE_BLOCK_CROSSES_INSTRUCTION_END",
        }:
            address = int(item["source"], 0)
            size = len(bytes.fromhex(item["raw_pe_bytes"]))
            stale_matches = CODE_RE.findall(item["cached_generated_geometry"])
        elif cls in {
            "DEPENDENT_TARGET_REQUIRES_PLANNED_SOURCE_REPARTITION",
            "PERSISTED_EXACT_INSTRUCTION_PROJECTION_GAP",
        }:
            address = int(item["target"], 0)
            size = 0
            stale_matches = TARGET_CODE_RE.findall(
                item["cached_generated_geometry"]
            )
        else:
            continue
        stale = {
            (int(begin, 16), int(begin, 16) + int(size_text))
            for begin, size_text in stale_matches
        }
        demand = demands.setdefault(
            address,
            {"address": address, "size": size, "stale": set(),
             "classes": set(), "reuse": reuse, "records": 0},
        )
        if demand["size"] and size and demand["size"] != size:
            raise RuntimeError(f"conflicting size for 0x{address:X}")
        demand["size"] = demand["size"] or size
        demand["stale"].update(stale)
        demand["classes"].add(cls)
        demand["reuse"] = demand["reuse"] and reuse
        demand["records"] += 1

    wanted = sorted(address for address, item in demands.items() if not item["size"])
    sizes = {}
    with args.instructions.open("rb") as stream:
        h = header(stream)
        va_i, size_i = h[b"va"], h[b"size"]
        for line in stream:
            row = line.rstrip(b"\r\n").split(b"\t")
            try:
                address = int(row[va_i], 0)
            except (ValueError, IndexError):
                continue
            index = bisect.bisect_left(wanted, address)
            if index < len(wanted) and wanted[index] == address:
                sizes[address] = int(row[size_i], 0)
    for address in wanted:
        if address not in sizes:
            raise RuntimeError(f"missing analyzer instruction 0x{address:X}")
        demands[address]["size"] = sizes[address]

    raw_regions = sorted(
        (min([item["address"]] + [begin for begin, _ in item["stale"]]),
         max([item["address"] + item["size"]]
             + [end for _, end in item["stale"]]))
        for item in demands.values()
    )
    regions = []
    for begin, end in raw_regions:
        if regions and begin <= regions[-1][1]:
            regions[-1] = (regions[-1][0], max(regions[-1][1], end))
        else:
            regions.append((begin, end))
    region_starts = [region[0] for region in regions]

    def relevant(begin, end):
        index = bisect.bisect_left(region_starts, end)
        return index != 0 and regions[index - 1][1] > begin

    code_spans = []
    with args.blocks.open("rb") as stream:
        h = header(stream)
        begin_i, end_i = h[b"start_va"], h[b"end_va"]
        for line in stream:
            row = line.rstrip(b"\r\n").split(b"\t")
            try:
                begin, end = int(row[begin_i], 0), int(row[end_i], 0)
            except (ValueError, IndexError):
                continue
            if relevant(begin, end):
                code_spans.append((begin, end))
    code_spans = sorted(set(code_spans))

    alignment_spans = []
    with args.data.open("rb") as stream:
        h = header(stream)
        begin_i, end_i = h[b"va"], h[b"end_va"]
        size_i, type_i, bytes_i = h[b"size"], h[b"data_type"], h[b"bytes"]
        for line in stream:
            row = line.rstrip(b"\r\n").split(b"\t")
            try:
                begin, end = int(row[begin_i], 0), int(row[end_i], 0)
                size = int(row[size_i], 0)
            except (ValueError, IndexError):
                continue
            raw = row[bytes_i]
            uniform = (
                size > 0 and len(raw) == size * 2
                and all(raw[index:index + 2] == raw[:2]
                        for index in range(0, len(raw), 2))
            )
            if row[type_i] == b"Alignment" and uniform and relevant(begin, end):
                alignment_spans.append((begin, end, int(raw[:2], 16)))
    alignment_spans = sorted(set(alignment_spans))

    results = []
    for address, item in sorted(demands.items()):
        candidate = (address, address + item["size"])
        stale = sorted(item["stale"])
        if item["reuse"]:
            exact_code = [
                span for span in code_spans
                if span[0] == candidate[0] and span[1] >= candidate[1]
            ]
            passed = len(exact_code) == 1 and any(
                span[0] == candidate[0] and span[1] >= candidate[1]
                for span in stale
            )
            results.append(
                {"address": f"0x{address:X}", "status": "PASS" if passed else "FAIL",
                 "action": "reuse", "classes": sorted(item["classes"]),
                 "candidate": [f"0x{candidate[0]:X}", f"0x{candidate[1]:X}"],
                 "records": item["records"]}
            )
            continue

        stale_begin = min([candidate[0]] + [span[0] for span in stale])
        stale_end = max([candidate[1]] + [span[1] for span in stale])
        repair_begin, repair_end = stale_begin, stale_end
        while True:
            previous = (repair_begin, repair_end)
            selected_code = select_code_spans(
                code_spans, repair_begin, repair_end,
                candidate[0], candidate[1]
            )
            repair_begin = min(
                [repair_begin] + [span[0] for span in selected_code]
            )
            repair_end = max(
                [repair_end] + [span[1] for span in selected_code]
            )
            for begin, end, _fill in alignment_spans:
                if begin < repair_end and repair_begin < end:
                    repair_begin = min(repair_begin, begin)
                    repair_end = max(repair_end, end)
            if previous == (repair_begin, repair_end):
                break
        selected_data = [
            (max(begin, repair_begin), min(end, repair_end), fill)
            for begin, end, fill in alignment_spans
            if begin < repair_end and repair_begin < end
        ]
        conflict = any(
            overlaps(code, data[:2]) for code in selected_code for data in selected_data
        )
        coverage = sorted(selected_code + [data[:2] for data in selected_data])
        uncovered = [] if covers(coverage, repair_begin, repair_end) else [
            [f"0x{repair_begin:X}", f"0x{repair_end:X}"]
        ]
        passed = bool(selected_code) and not conflict and not uncovered
        results.append(
            {"address": f"0x{address:X}", "status": "PASS" if passed else "FAIL",
             "action": "repartition", "classes": sorted(item["classes"]),
             "candidate": [f"0x{candidate[0]:X}", f"0x{candidate[1]:X}"],
             "repair": [f"0x{repair_begin:X}", f"0x{repair_end:X}"],
             "code_spans": [[f"0x{x:X}", f"0x{y:X}"] for x, y in selected_code],
             "data_spans": [[f"0x{x:X}", f"0x{y:X}", f"0x{fill:02X}"]
                            for x, y, fill in selected_data],
             "code_data_conflict": conflict, "uncovered_old_ranges": uncovered,
             "records": item["records"]}
        )

    failed = sum(item["status"] != "PASS" for item in results)
    output = {
        "source_audit_sha256": EXPECTED_JSON,
        "input_records": sum(item["records"] for item in demands.values()),
        "unique_geometry_demands": len(results),
        "passed": len(results) - failed,
        "failed": failed,
        "results": results,
    }
    args.output.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({key: output[key] for key in (
        "input_records", "unique_geometry_demands", "passed", "failed")},
        separators=(",", ":")))
    print(f"output={args.output}")
    print(f"sha256={sha(args.output)}")
    raise SystemExit(0 if failed == 0 else 2)


if __name__ == "__main__":
    main()
