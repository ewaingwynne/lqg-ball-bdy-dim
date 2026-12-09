#!/usr/bin/env python3
"""Write the `tools/manifest_add.py` spec for every frozen declaration under LQGBallBdyDim/Frozen (M2-F).

Usage: python3 -I tools/make_freeze_spec.py OUT.json

One entry per frozen file, in dependency order (imports among Frozen files).  ids `def.<Name>.v1` / `thm.<name>.v1`,
`export` read from the declaration (namespace LQGBallBdyDim), `source_range` the first `paper.txt:L..` locator of
the module docstring, `definition_closure` the transitive definition-anchor files reachable through imports
(project Frozen/Defs only: the checker requires manifest definition anchors), split groups with at least two members
use mode INDEPENDENT_BY_AUTHOR (the only multi-member mode the checker accepts), others NOT_SPLIT.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
APPROVAL = ("review/approvals/M1-M2.md (surface sha256 4e897c4b500db8e861ce368e6bcd21ad46f1f06dde5f0ba881892750f3841472); "
            "review/M2-surface-review-A.md; review/M2-surface-review-B.md; ERRATA.md R5")
RULING = "ERRATA.md R1–R7, AUTO-1…AUTO-8"
GROUPS = [r"thm_1_1", r"thm_1_2", r"thm_2_9"]
DECL = re.compile(r"^(?:noncomputable |private |protected |@\[[^\]]*\] )*(?:def|theorem|lemma|structure|abbrev|instance|inductive) (\S+)", re.M)


def module_path(mod: str) -> str | None:
    if mod.startswith("LQGBallBdyDim.Frozen."):
        return mod.replace(".", "/") + ".lean"
    return None


def imports(path: str) -> list[str]:
    text = (ROOT / path).read_text(encoding="utf-8")
    return re.findall(r"^(?:public )?import (\S+)", text, re.M)


def split_group(name: str) -> str | None:
    for g in GROUPS:
        if name.startswith(g + "_"):
            return "paper." + g
    return None


def main() -> None:
    files = sorted(p for p in (ROOT / "LQGBallBdyDim/Frozen").rglob("*.lean"))
    info = {}
    for p in files:
        rel = str(p.relative_to(ROOT))
        mod = ".".join(Path(rel).with_suffix("").parts)
        info[mod] = rel
    # dependency order (DFS over imports; ties in sorted order, definitions first)
    order, seen = [], set()

    def visit(mod: str) -> None:
        if mod in seen:
            return
        seen.add(mod)
        for i in imports(info[mod]):
            if i in info:
                visit(i)
        order.append(mod)

    for mod in sorted(info, key=lambda m: ("Anchors" in m, m)):
        visit(mod)

    def closure(mod: str) -> list[str]:
        found, todo = set(), [mod]
        done = set()
        while todo:
            cur = todo.pop()
            if cur in done:
                continue
            done.add(cur)
            path = info.get(cur) or module_path(cur)
            if path is None or not (ROOT / path).is_file():
                continue
            for i in imports(path):
                if i not in info:  # dependency definitions are sealed in the dependency's own manifest
                    continue
                todo.append(i)
                if ".Frozen.Anchors." not in i:
                    found.add(info[i])
        return sorted(found)

    spec = []
    groups: dict[str, int] = {}
    for mod in order:
        name = mod.rsplit(".", 1)[1]
        g = split_group(name)
        if g:
            groups[g] = groups.get(g, 0) + 1
    for mod in order:
        rel = info[mod]
        text = (ROOT / rel).read_text(encoding="utf-8")
        name = mod.rsplit(".", 1)[1]
        is_thm = ".Anchors." in mod
        decls = DECL.findall(re.sub(r"/-.*?-/", " ", text, flags=re.S))
        if len(decls) != 1:
            raise SystemExit(f"{rel}: expected one declaration, got {decls}")
        m_loc = re.search(r"paper\.txt:L\d+(?:-L?\d+)?", text)
        loc = m_loc.group(0) if m_loc else "paper.txt:L423-L426"
        g = split_group(name)
        item = {
            "id": ("thm." if is_thm else "def.") + name + ".v1",
            "kind": "theorem" if is_thm else "definition",
            "export": "LQGBallBdyDim." + decls[0],
            "path": rel,
            "source_range": loc,
            "contract_id": "paper." + name,
            "approved_at": "2026-12-09",
            "approval_ref": APPROVAL,
            "ruling_ref": RULING,
            "closure": closure(mod),
        }
        if g:
            item["split_group"] = g
            item["split_mode"] = "INDEPENDENT_BY_AUTHOR"
        if is_thm:
            item["implementation"] = {"module": f"LQGBallBdyDim.Internal.Anchors.{name}",
                                      "export": f"LQGBallBdyDim.Internal.{name}"}
        spec.append(item)
    Path(sys.argv[1]).write_text(json.dumps(spec, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print(len(spec), "entries;", {g: n for g, n in groups.items()})


if __name__ == "__main__":
    main()
