#!/usr/bin/env python3
"""Generate graph/anchor-table.md (frozen anchors used as graph nodes) from frozen-anchor-manifest.json.

Usage: python3 -I tools/make_anchor_table.py   (orchestrator only)

Theorem anchors are the graph roots; a selection of source-facing definition anchors are `KIND: definition` graph nodes
(ID `def:<Lean name>`). Each row gives the identity fields extractors copy verbatim and the owning slice.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NS = "LQGBallBdyDim."

# Lean theorem name -> (graph node id, owning slice, source item)
THEOREMS = {
    'thm_1_1_euclid': ('thm:1.1.euclid', 'A', 'Thm 1.1 (1.6), Euclidean ess sup (R2)'),
    'thm_1_1_euclid_ae_le': ('thm:1.1.euclid.ae-le', 'A', 'Thm 1.1, Euclidean a.s. upper bound companion (R2)'),
    'thm_1_1_euclid_lower': ('thm:1.1.euclid.lower', 'A', 'Thm 1.1, Euclidean positive-probability lower bound companion (R2)'),
    'thm_1_1_quantum': ('thm:1.1.quantum', 'A', 'Thm 1.1 (1.6), quantum ess sup (R2)'),
    'thm_1_1_quantum_ae_le': ('thm:1.1.quantum.ae-le', 'A', 'Thm 1.1, quantum a.s. upper bound companion (R2)'),
    'thm_1_1_quantum_lower': ('thm:1.1.quantum.lower', 'A', 'Thm 1.1, quantum positive-probability lower bound companion (R2)'),
    'thm_1_1_sqrt83_of_dGamma': ('thm:1.1.sqrt83', 'A', 'Thm 1.1 values 5/4 and 3 at gamma = sqrt(8/3), conditional on d_gamma = 4 (R3)'),
    'thm_1_2_euclid_metric': ('thm:1.2.euclid.metric', 'A', 'Thm 1.2 (1.11), Euclidean, metric thick points only, ess sup (R2, AUTO-2)'),
    'thm_1_2_euclid_metric_ae_le': ('thm:1.2.euclid.metric.ae-le', 'A', 'Thm 1.2, Euclidean, metric thick points only, a.s. upper bound on the closed interval (R2)'),
    'thm_1_2_euclid_metric_lower': ('thm:1.2.euclid.metric.lower', 'A', 'Thm 1.2, Euclidean, metric thick points only, positive-probability lower bound (R2)'),
    'thm_1_2_euclid_both': ('thm:1.2.euclid.both', 'A', 'Thm 1.2 (1.11), Euclidean, T^alpha and metric thick points, ess sup (R2, AUTO-2)'),
    'thm_1_2_euclid_both_ae_le': ('thm:1.2.euclid.both.ae-le', 'A', 'Thm 1.2, Euclidean, T^alpha and metric thick points, a.s. upper bound on the closed interval (R2)'),
    'thm_1_2_euclid_both_lower': ('thm:1.2.euclid.both.lower', 'A', 'Thm 1.2, Euclidean, T^alpha and metric thick points, positive-probability lower bound (R2)'),
    'thm_1_2_quantum_metric': ('thm:1.2.quantum.metric', 'A', 'Thm 1.2 (1.11), quantum, metric thick points only, ess sup (R2, AUTO-2)'),
    'thm_1_2_quantum_metric_ae_le': ('thm:1.2.quantum.metric.ae-le', 'A', 'Thm 1.2, quantum, metric thick points only, a.s. upper bound on the closed interval (R2)'),
    'thm_1_2_quantum_metric_lower': ('thm:1.2.quantum.metric.lower', 'A', 'Thm 1.2, quantum, metric thick points only, positive-probability lower bound (R2)'),
    'thm_1_2_quantum_both': ('thm:1.2.quantum.both', 'A', 'Thm 1.2 (1.11), quantum, T^alpha and metric thick points, ess sup (R2, AUTO-2)'),
    'thm_1_2_quantum_both_ae_le': ('thm:1.2.quantum.both.ae-le', 'A', 'Thm 1.2, quantum, T^alpha and metric thick points, a.s. upper bound on the closed interval (R2)'),
    'thm_1_2_quantum_both_lower': ('thm:1.2.quantum.both.lower', 'A', 'Thm 1.2, quantum, T^alpha and metric thick points, positive-probability lower bound (R2)'),
    'thm_1_2_empty': ('thm:1.2.empty', 'A', 'Thm 1.2, emptiness for alpha outside the closed interval'),
    'thm_1_5': ('thm:1.5', 'A', 'Thm 1.5 existence/uniqueness (copy of KPZ thm_1_3)'),
    'hypotheses_satisfiable': ('aux:nonvacuity', 'A', 'non-vacuity of the standing hypotheses'),
    'xi_gamma_mem_interval': ('aux:xi-mem-interval', 'A', 'alpha = xi lies in the open interval of Thm 1.2 (L342-L352)'),
    'thm_2_9_alpha': ('thm:2.9.alpha', 'B', 'Thm 2.9, for each alpha a.s. (R6)'),
    'thm_2_9_full': ('thm:2.9.full', 'B', 'Thm 2.9, sup over alpha with alpha-uniform rate (R7)'),
    'thm_2_9_hyp_satisfiable': ('aux:thm2.9-nonvacuity', 'B', 'non-vacuity of the Thm 2.9 hypotheses (F = univ, q = 0)'),
}
# Lean definition name -> (owning slice, source item)
DEFINITIONS = {
    'ballBdy': ('A', 'boundary of the D_h-ball B_s, paper.txt L195'),
    'esssupP': ('A', 'essential supremum (1.5), paper.txt L197-L199'),
    'supDistBall': ('A', 'sup of D_h(u,v) over u,v in B_eps(z), in (1.10), paper.txt L314-L318'),
    'metricThickPts': ('A', 'metric alpha-thick points (1.10), paper.txt L310-L318'),
    'genBdySet': ('B', 'the subset of the ball boundary in Thm 2.9 (rational-scale form), paper.txt L1027-L1060'),
}

def main() -> None:
    man = json.loads((ROOT / "frozen-anchor-manifest.json").read_text(encoding="utf-8"))
    by = {a["export"].removeprefix(NS): a for a in man["anchors"]}
    missing = [n for n in list(THEOREMS) + list(DEFINITIONS) if n not in by]
    if missing:
        raise SystemExit(f"not in manifest: {missing}")
    rows = []
    for n, (nid, sl, item) in THEOREMS.items():
        rows.append((nid, "theorem", sl, item, by[n]))
    for n, (sl, item) in DEFINITIONS.items():
        nid = "def:" + n.replace("'", "_prime").replace("?", "_opt").replace("!", "_bang")
        rows.append((nid, "definition", sl, item, by[n]))
    md = ["# Frozen anchors in the graph (generated by tools/make_anchor_table.py from frozen-anchor-manifest.json)", "",
          "Copy these identity fields exactly into the node you own (FROZEN_FILE = path, FROZEN_DECL = export, "
          "FROZEN_ANCHOR_ID = manifest id, FROZEN_ABI_SHA256 = abi, CONTRACT_ID / CONTRACT_VERSION = contract). Theorem "
          "anchors are the graph roots; the definition anchors listed are `KIND: definition` nodes. Other source "
          "definitions are ordinary nodes with `-` in every FROZEN_* field.", "",
          "| node | kind | slice | source item | manifest id | FROZEN_FILE | FROZEN_DECL | FROZEN_ABI_SHA256 | contract | range |",
          "|---|---|---|---|---|---|---|---|---|---|"]
    for nid, kind, sl, item, a in rows:
        md.append(f"| `{nid}` | {kind} | {sl} | {item} | `{a['id']}` | `{a['path']}` | `{a['export']}` | "
                  f"`{a['abi_sha256']}` | `{a['contract']['id']}` v{a['contract']['version']} | {a['source']['range']} |")
    (ROOT / "graph/anchor-table.md").write_text("\n".join(md) + "\n", encoding="utf-8")
    (ROOT / "graph/anchors.json").write_text(json.dumps([r[0] for r in rows], indent=1) + "\n", encoding="utf-8")
    print(len(THEOREMS), "theorem roots;", len(DEFINITIONS), "definition anchors")


if __name__ == "__main__":
    main()
