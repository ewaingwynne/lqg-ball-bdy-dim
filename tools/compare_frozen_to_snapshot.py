#!/usr/bin/env python3
"""Compare every frozen file with the approved probe snapshot (review/approvals/M1-M2-probes), declaration by declaration.

Usage: python3 -I tools/compare_frozen_to_snapshot.py

Per snapshot file: the block from the first docstring/declaration line after the module docstring through the end of the
declaration body must be byte-identical in the frozen file (theorem anchors: after undoing the proof-region markers, i.e.
`:=\\n-- FROZEN_ANCHOR_PROOF_BEGIN\\n  by sorry\\n-- ...END\\n-- FROZEN_ANCHOR_SUFFIX_BEGIN` -> `:= by\\n  sorry`; sealed bodies
are mapped back the same way).  Also checks the module docstring and imports (other than the added provider import).
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SNAP = ROOT / "review/approvals/M1-M2-probes"


def decl_block(text: str) -> str:
    """Docstring-through-body block: everything from the `@[expose] public section` line to the final `end` line."""
    i = text.index("@[expose] public section")
    block = text[i:]
    return block[:block.rindex("\nend LQGBallBdyDim")]


def main() -> int:
    bad, n = 0, 0
    for part in ("A", "B"):
        for d in ("Defs", "Anchors"):
            for f in sorted((SNAP / part / d).glob("*.lean.txt")):
                name = f.name[:-len(".lean.txt")]
                snap = f.read_text(encoding="utf-8")
                path = ROOT / f"LQGBallBdyDim/Frozen/{d}/{name}.lean"
                frozen = path.read_text(encoding="utf-8")
                if d == "Anchors":
                    frozen = re.sub(r"\n?-- FROZEN_ANCHOR_SUFFIX_END\n$", "\n", frozen)
                    frozen = frozen.replace("-- FROZEN_ANCHOR_PREFIX_BEGIN\n", "", 1)
                    frozen, k = re.subn(r":=\n-- FROZEN_ANCHOR_PROOF_BEGIN\n  by [^\n]*\n-- FROZEN_ANCHOR_PROOF_END\n"
                                        r"-- FROZEN_ANCHOR_SUFFIX_BEGIN\n", ":= by\n  sorry\n", frozen)
                    frozen = frozen.replace(f"import LQGBallBdyDim.Internal.Anchors.{name}\n", "", 1)
                    if k != 1:
                        print("MARKERS", name); bad += 1; continue
                # strip banner (and attribution comments) before `module`
                frozen = frozen[frozen.index("\nmodule\n") + 1:] if "\nmodule\n" in frozen else frozen
                ok_block = decl_block(snap) == decl_block(frozen)
                ok_all = snap == frozen
                n += 1
                if not (ok_block and ok_all):
                    bad += 1
                    print("MISMATCH", d, name, "block" if not ok_block else "whole-file")
    print(f"compared {n} files: {n - bad} identical (declaration block and whole file modulo banner/markers/provider import), {bad} different")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
