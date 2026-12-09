#!/usr/bin/env python3
"""Write the real providers of the M2-F re-export anchors (prop_1_5, prop_1_7_*, prop_4_2_*, prop_4_7).

Usage: python3 -I tools/make_reexport_providers.py   (prints the `tools/seal.py` arguments)

Each provider `LQGBallBdyDim.Internal.Anchors.<name>` states `LQGBallBdyDim.Internal.<name>` with the type of
the sealed dependency theorem (`type_of% @BipolarBusemann.<dep>`) and proves it by that theorem; prop_4_7 states the
anchor's conclusion explicitly and proves it from the internal `lemma45` of the dependency.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
from freeze_from_probe import BANNER  # noqa: E402

DEPS = {"prop_1_5": "thm_1_6", "prop_1_7_i": "thm_1_7_i", "prop_1_7_ii": "thm_1_7_ii", "prop_1_7_iii": "thm_1_7_iii",
        "prop_1_7_iv": "thm_1_7_iv", "prop_4_2_exists_y": "prop_1_8_exists_y", "prop_4_2_i": "prop_1_8_i",
        "prop_4_2_ii": "prop_1_8_ii", "prop_4_2_iii": "prop_1_8_iii", "prop_4_2_iv": "prop_1_8_iv",
        "prop_4_2_v": "prop_1_8_v", "prop_4_2_exists_z": "prop_1_8_exists_z", "prop_4_2_law_z": "prop_1_8_law_z"}


def header(name: str, imports: list[str], doc: str) -> str:
    return (BANNER + "module\n\n" + "\n".join(f"public import {i}" for i in imports) + "\n\n/-!\n# Provider for `LQGBallBdyDim."
            + name + "`\n\n" + doc + "\n-/\n\npublic section\n\nnamespace LQGBallBdyDim.Internal\n\n")


def anchor_args(name: str) -> str:
    """Names of the explicit binders `(a b : T)` of the frozen theorem, before its top-level colon."""
    text = (ROOT / f"LQGBallBdyDim/Frozen/Anchors/{name}.lean").read_text(encoding="utf-8")
    stmt = text[text.index("\ntheorem " + name) + len("\ntheorem " + name):text.index("FROZEN_ANCHOR_PROOF_BEGIN")]
    names, depth, i = [], 0, 0
    while i < len(stmt):
        c = stmt[i]
        if depth == 0 and c == ":":
            break
        if depth == 0 and c == "(":
            j = i + 1
            d = 1
            while d:
                d += {"(": 1, ")": -1}.get(stmt[j], 0)
                j += 1
            group = stmt[i + 1:j - 1]
            names.extend(group.split(" :")[0].split())
            i = j
            continue
        i += 1
    return " ".join(names)


def main() -> None:
    args = []
    for name, dep in DEPS.items():
        dest = ROOT / f"LQGBallBdyDim/Internal/Anchors/{name}.lean"
        text = header(name, ["Mathlib", "BipolarBusemann.Frozen.Anchors." + dep],
                      f"Re-export of the sealed `BipolarBusemann.{dep}` (the statements agree: ERRATA.md R4, AUTO-13).")
        text += f"theorem {name} : type_of% @BipolarBusemann.{dep} := @BipolarBusemann.{dep}\n\nend LQGBallBdyDim.Internal\n"
        dest.write_text(text, encoding="utf-8")
        args.append(f"thm.{name}.v1={anchor_args(name)}")
    name = "prop_4_7"
    anchor = (ROOT / f"LQGBallBdyDim/Frozen/Anchors/{name}.lean").read_text(encoding="utf-8")
    stmt = anchor[anchor.index("theorem prop_4_7"):anchor.index("-- FROZEN_ANCHOR_PROOF_BEGIN")]
    stmt = stmt.rstrip()
    assert stmt.endswith(":=")
    imports = ["Mathlib", "BipolarBusemann.Frozen.Walk.Weights_lawZ", "BipolarBusemann.Internal.Section4.Lemma45Done2"]
    text = header(name, imports, "Proof from the internal `BipolarBusemann.Internal.Section4.lemma45` of the dependency.")
    text += ("open BipolarBusemann MeasureTheory ProbabilityTheory\n\n" + stmt.replace("theorem prop_4_7", "theorem prop_4_7", 1)
             + "\n  ⟨(BipolarBusemann.Internal.Section4.lemma45 W xdp true k).1,\n   (BipolarBusemann.Internal.Section4.lemma45 W xdp true k).2.1⟩\n\nend LQGBallBdyDim.Internal\n")
    (ROOT / f"LQGBallBdyDim/Internal/Anchors/{name}.lean").write_text(text, encoding="utf-8")
    args.append(f"thm.{name}.v1={anchor_args(name)}")
    print(" ".join(args))


if __name__ == "__main__":
    main()
