# Proof dependency database: The dimension of the boundary of a Liouville quantum gravity metric ball

GRAPH_VERSION: 4
ROOTS: thm:1.1.euclid, thm:1.1.euclid.ae-le, thm:1.1.euclid.lower, thm:1.1.quantum, thm:1.1.quantum.ae-le, thm:1.1.quantum.lower, thm:1.1.sqrt83, thm:1.2.euclid.metric, thm:1.2.euclid.metric.ae-le, thm:1.2.euclid.metric.lower, thm:1.2.euclid.both, thm:1.2.euclid.both.ae-le, thm:1.2.euclid.both.lower, thm:1.2.quantum.metric, thm:1.2.quantum.metric.ae-le, thm:1.2.quantum.metric.lower, thm:1.2.quantum.both, thm:1.2.quantum.both.ae-le, thm:1.2.quantum.both.lower, thm:1.2.empty, thm:1.5, aux:nonvacuity, aux:xi-mem-interval, thm:2.9.alpha, thm:2.9.full, aux:thm2.9-nonvacuity
CORPUS: source/paper.txt sha256:9c4c30d2dedd2f849ee449e7d19159265b8c940ace2ed89ff45921d5effd3490; formulas source/arxiv-src/lqg-ball-bdy-final.tex sha256:9607871ee7434f60325ea75d43e90c829138c53310d1df4ab3a41e0a1ba39f75; cited inputs in source/secondary (hashes in source/SHA256SUMS); repair records for SOURCE_GAP and adopted re-route steps review/source-audit/S1.md, S2.md, S3.md, S4.md (hashes in graph/EXTRACTION_SPEC.md §2)
CONVENTIONS: see graph/EXTRACTION_SPEC.md §3 (rulings R1-R7, AUTO-1-AUTO-8, source findings S1-S4)
STANDING_ASSUMPTIONS: asm:setting
EXTERNAL_POLICY: cited results and named standard theorems explicitly invoked by a proof are KIND external leaves (graph/EXTRACTION_SPEC.md §5); results formalized in the base LQGMetric library or the KPZ dependency are ext:dfg19-*, ext:gp19b-*, ext:kpz-* leaves; adopted re-routes are KIND route alternatives beside the source's route
FROZEN_ANCHORS: thm:1.1.euclid, thm:1.1.euclid.ae-le, thm:1.1.euclid.lower, thm:1.1.quantum, thm:1.1.quantum.ae-le, thm:1.1.quantum.lower, thm:1.1.sqrt83, thm:1.2.euclid.metric, thm:1.2.euclid.metric.ae-le, thm:1.2.euclid.metric.lower, thm:1.2.euclid.both, thm:1.2.euclid.both.ae-le, thm:1.2.euclid.both.lower, thm:1.2.quantum.metric, thm:1.2.quantum.metric.ae-le, thm:1.2.quantum.metric.lower, thm:1.2.quantum.both, thm:1.2.quantum.both.ae-le, thm:1.2.quantum.both.lower, thm:1.2.empty, thm:1.5, aux:nonvacuity, aux:xi-mem-interval, thm:2.9.alpha, thm:2.9.full, aux:thm2.9-nonvacuity, def:ballBdy, def:esssupP, def:supDistBall, def:metricThickPts, def:genBdySet
FROZEN_MANIFEST: frozen-anchor-manifest.json | sha256:813cf17d536cbd431ce87b2d7018bd472d71476cf824fb584783b0705bb12966
WRITER: orchestrator/opus-5.5/session-b1a3465a
GLOBAL_REVIEWER: reviewer-global/sonnet
GLOBAL_REVIEW_REF: graph/reviews/global.review.md

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
`ROUTES` lists alternative `KIND: route` nodes; one route is sufficient.
Lean fields are initialized planning metadata and are not evaluated here.

## Nodes
