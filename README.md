# lqg-ball-bdy-dim

Lean 4 formalization of E. Gwynne, *The dimension of the boundary of a Liouville quantum gravity metric ball*,
arXiv:1909.08588 (Comm. Math. Phys.). It proves, for the whole-plane GFF and a strong γ-LQG metric, Theorem 1.1
(essential suprema of the Euclidean and quantum dimensions of ∂𝓑_s), Theorem 1.2 (the same for ∂𝓑_s ∩ T̂^α and
∂𝓑_s ∩ T^α ∩ T̂^α), Theorem 2.9 (generalized upper bound), the Theorem 1.5 re-export, and the intermediate results
of Sections 2 and 4–6 and Appendix A.

**Status:** all 31 anchors (26 theorems, 5 definitions) are sealed and proved; no `sorry`, standard axioms only.
The γ = √(8/3) values are conditional on `dGamma (√(8/3)) = 4` (ruling R3).

* Paper → Lean map, deviations from the printed paper and source repairs: [`RESULTS.md`](RESULTS.md).
* Anchor ledger: `STATUS.md`; rulings and decisions: `ERRATA.md`; plan: `PLAN.md`; audits: `review/audits/`;
  dependency graph: `DEPGRAPH.md`.

## Setup

Lean `v4.34.0-rc2`, Mathlib `a4c8ef0a`. Dependencies (via Lake, unmodified): `leobon12/lean-formalizations` @ `d9e0f7d`
(public) and `ewaingwynne/lqg-metric-kpz` @ `608463d` (private; our formalization of arXiv:1905.11790).

## Build and verify

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
lake build                          # all modules under LQGBallBdyDim/
tools/check.sh                      # full gate (--quick skips the build)
python3 -I tools/check_results.py   # names in RESULTS.md exist and are axiom-clean
```

Not a Lean module project (the base library is not modular); there is no root aggregator, `lake build` globs the
submodules. Layout: `LQGBallBdyDim/Frozen/` (author-approved anchors, one declaration per file),
`Internal/` (proofs), `Infrastructure/` (reusable GFF mathematics). Provenance: `PROVENANCE.md`.
