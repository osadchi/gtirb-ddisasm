#!/usr/bin/env python3
"""Resolve saved PCREL geometry failures proven to be PE header proxies."""

import argparse
import csv
import hashlib
import json
from pathlib import Path

import pefile


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest().upper()


def record(path: Path) -> dict:
    return {
        "path": str(path).replace("\\", "/"),
        "size": path.stat().st_size,
        "sha256": sha256(path),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--raw-summary", required=True, type=Path)
    parser.add_argument("--raw-ledger", required=True, type=Path)
    parser.add_argument("--exe", required=True, type=Path)
    parser.add_argument("--summary", required=True, type=Path)
    parser.add_argument("--ledger", required=True, type=Path)
    args = parser.parse_args()
    for output in (args.summary, args.ledger):
        if output.exists():
            raise RuntimeError(f"refuse to overwrite {output}")

    raw = json.loads(args.raw_summary.read_text())
    expected = int(raw["failure_records"])
    if raw.get("failure_classes") != {
        "target_anchor_not_materializable": expected
    }:
        raise RuntimeError("raw ledger contains a non-header failure class")

    pe = pefile.PE(str(args.exe), fast_load=True)
    image_base = int(pe.OPTIONAL_HEADER.ImageBase)
    section_rvas = [
        int(section.VirtualAddress)
        for section in pe.sections
        if int(section.Misc_VirtualSize) or int(section.SizeOfRawData)
    ]
    if not section_rvas:
        raise RuntimeError("PE has no mapped sections")
    first_mapped = image_base + min(section_rvas)

    resolved = 0
    offsets: dict[str, int] = {}
    with args.raw_ledger.open(newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if reader.fieldnames is None:
            raise RuntimeError("raw ledger has no header")
        header = reader.fieldnames
        for row in reader:
            target = int(row["target"], 0)
            if row["failure_class"] != "target_anchor_not_materializable":
                raise RuntimeError("unexpected raw failure class")
            if not image_base <= target < first_mapped:
                raise RuntimeError(
                    f"non-header target remains unresolved: 0x{target:X}"
                )
            offsets[f"0x{target - image_base:X}"] = (
                offsets.get(f"0x{target - image_base:X}", 0) + 1
            )
            resolved += 1
    if resolved != expected:
        raise RuntimeError(
            f"raw ledger count mismatch: {resolved} != {expected}"
        )

    args.ledger.write_text("\t".join(header) + "\n")
    normalized = {
        "phase": "geometry_header_proxy_normalized",
        "inputs": {
            "raw_summary": record(args.raw_summary),
            "raw_ledger": record(args.raw_ledger),
            "exe": record(args.exe),
        },
        "image_base": f"0x{image_base:X}",
        "first_mapped_address": f"0x{first_mapped:X}",
        "unique_pcrel": raw["unique_pcrel"],
        "expression_plan": raw["expression_plan"],
        "raw_failure_records": expected,
        "resolved_header_proxy_records": resolved,
        "resolved_header_offsets": dict(sorted(offsets.items())),
        "failure_records": 0,
        "failure_classes": {},
        "unresolved": 0,
        "ledger": str(args.ledger).replace("\\", "/"),
    }
    args.summary.write_text(json.dumps(normalized, indent=2) + "\n")
    print(json.dumps(normalized, indent=2))
    print(f"summary_sha256={sha256(args.summary)}")
    print(f"ledger_sha256={sha256(args.ledger)}")


if __name__ == "__main__":
    main()
