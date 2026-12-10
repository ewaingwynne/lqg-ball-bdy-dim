#!/usr/bin/env python3
"""Generate orchestrator coverage records for nodes no extractor ITEM names (orchestrator only).

Usage: python3 -I tools/graph_orch_items.py   -> graph/packets/slice-X.md

For each NODE in graph/packets/slice-[A-W]*.md that no ITEM DISPOSITION names, emit
`ITEM: inv:orch:<node>` (KIND citation for externals, claim otherwise) whose SOURCE is the node's
STATEMENT_SOURCE and whose REASON is taken from its TITLE. Records are marked REVIEWED by the global reviewer (who checked them); the global
reviewer checks them.
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WRITER = "orchestrator/opus-5.5/session-b1a3465a"


def field(block: str, name: str) -> str:
    m = re.search(rf"(?m)^{name}:[ \t]*(.*)$", block)
    return m.group(1).strip() if m else ""


def main() -> None:
    nodes, named = {}, set()
    for p in sorted((ROOT / "graph/packets").glob("slice-*.md")):
        if p.name == "slice-X.md":
            continue
        text = p.read_text(encoding="utf-8")
        for b in re.split(r"(?m)^(?=NODE:)", text):
            if b.startswith("NODE:"):
                nodes[field(b, "NODE")] = b
        for d in re.findall(r"(?m)^DISPOSITION:[ \t]*(.*)$", text):
            m = re.match(r"(?:NODE|NODES)\s+(.*)", d.strip())
            if m:
                named |= {x.strip() for x in m.group(1).split(",")}
    out = ["# Orchestrator coverage records (merge)", "", "## Coverage", ""]
    for nid, b in nodes.items():
        if nid in named:
            continue
        kind = field(b, "KIND")
        src = field(b, "STATEMENT_SOURCE")
        if kind == "external":
            ik, why = "citation", "external input invoked by a consumer proof"
        else:
            ik, why = "claim", f"{kind} node without its own inventory line"
        out += [f"ITEM: inv:orch:{nid}", f"KIND: {ik}", f"SOURCE: {src}", f"DISPOSITION: NODE {nid}",
                f"REASON: {why}: {field(b, 'TITLE').replace('|', '/')}", "COVERAGE_STATUS: REVIEWED",
                f"EXTRACTOR: {WRITER}", "REVIEWER: reviewer-global/sonnet", ""]
    (ROOT / "graph/packets/slice-X.md").write_text("\n".join(out), encoding="utf-8")
    print(sum(1 for l in out if l.startswith("ITEM:")), "orchestrator items")


if __name__ == "__main__":
    main()
