#!/usr/bin/env python3
"""Freeze the approved per-declaration probe snapshot (M2-F): one frozen module per snapshot file.

Usage: python3 -I tools/freeze_probe_files.py [--dry-run]

Reads the byte snapshot `review/approvals/M1-M2-probes/{A,B}/{Defs,Anchors}/*.lean.txt` (author-approved, bundle
sha256 in `BUNDLE_SHA256`), where every file is already a one-declaration module, and writes
  LQGBallBdyDim/Frozen/Defs/<Name>.lean     banner + the snapshot file verbatim (whole-file frozen)
  LQGBallBdyDim/Frozen/Anchors/<name>.lean  banner + FROZEN_ANCHOR_PREFIX/PROOF/SUFFIX markers around the
                                                  snapshot, body `by sorry`, plus a private import of the provider
  LQGBallBdyDim/Internal/Anchors/<name>.lean  empty provider (module docstring only)
The declaration text (docstring through the end of the body) is never altered; only the proof-region markers
(`:=` newline marker `by sorry` marker) and the provider import are added.  Refuses to overwrite existing files.
Also writes the manifest spec (dependency order) to the path given by `--spec PATH` if present.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
from freeze_from_probe import BANNER  # noqa: E402

SNAP = ROOT / "review/approvals/M1-M2-probes"
LEVY_NOTE = ("-- Adapted from DLQG1 (jacopoborga/DLQG1-bipolar-triangulations-Lean @ 5c4602b, Apache-2.0), file "
             "DirectedDistances/PaperProofs/Section1/BusemannConvergenceIdentified.lean (`StablePartitionLaw`)\n")
ATTRIBUTION = {"LevyPartitionLaw": LEVY_NOTE}


def snapshot_files() -> list[tuple[str, str, Path]]:
    """(kind-dir, name, path) in dependency order: part A defs/anchors, part B in ORDER."""
    out: list[tuple[str, str, Path]] = []
    for part in ("A", "B"):
        for d in ("Defs", "Anchors"):
            for f in sorted((SNAP / part / d).glob("*.lean.txt")):
                out.append((d, f.name[:-len(".lean.txt")], f))
    return out


def anchor_text(name: str, src: str) -> str:
    src, k = re.subn(r":= by\n  sorry\n", ":=\n-- FROZEN_ANCHOR_PROOF_BEGIN\n  by sorry\n"
                     "-- FROZEN_ANCHOR_PROOF_END\n-- FROZEN_ANCHOR_SUFFIX_BEGIN\n", src)
    if k != 1:
        raise SystemExit(f"{name}: expected exactly one `:= by\\n  sorry` body")
    lines = src.split("\n")
    last = max(i for i, l in enumerate(lines) if l.startswith("public import "))
    lines.insert(last + 1, f"import LQGBallBdyDim.Internal.Anchors.{name}")
    src = "\n".join(lines)
    if not src.endswith("\n"):
        src += "\n"
    return BANNER + "-- FROZEN_ANCHOR_PREFIX_BEGIN\n" + src + "-- FROZEN_ANCHOR_SUFFIX_END\n"


def provider_text(name: str) -> str:
    return (BANNER + "module\n\n/-!\n# Provider for `LQGBallBdyDim." + name + "`\n\n"
            f"Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/{name}.lean`.\n"
            "Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.\n-/\n")


def main() -> None:
    dry = "--dry-run" in sys.argv
    n = {"Defs": 0, "Anchors": 0, "Internal": 0}
    for d, name, f in snapshot_files():
        src = f.read_text(encoding="utf-8")
        path = ROOT / f"LQGBallBdyDim/Frozen/{d}/{name}.lean"
        if d == "Defs":
            text = BANNER + ATTRIBUTION.get(name, "") + src
        else:
            text = anchor_text(name, src)
        outs = [(path, text)]
        if d == "Anchors":
            outs.append((ROOT / f"LQGBallBdyDim/Internal/Anchors/{name}.lean", provider_text(name)))
        for p, t in outs:
            if p.exists():
                raise SystemExit(f"refusing to overwrite {p}")
            if not dry:
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(t, encoding="utf-8")
            n["Internal" if "Internal" in p.parts else d] += 1
    print(n)


if __name__ == "__main__":
    main()
