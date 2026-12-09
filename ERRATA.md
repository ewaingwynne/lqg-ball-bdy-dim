# Errata, author rulings (R-n) and orchestrator decisions (AUTO-n)

AUTO decisions are logged here with a retroactive veto for the author. Rulings R-n record the author's
answers to approval packets.

## Author rulings

Answered 2026-12-09 (one question set, PLAN.md §11); the author took every recommended default.

- R1 (Q1): the KPZ formalization `ewaingwynne/lqg-metric-kpz` @ `608463d` is a Lake git dependency; its
  build artifacts are hard-linked from `~/lqg-metric-kpz/.lake`, which stays at that commit, uncleaned.
- R2 (Q2): esssup is the literal (1.4) with `P` as outer measure (frozen definition), plus companion
  anchors: a.s. dim ≤ c, and for every Δ < c a measurable event of positive probability on which dim ≥ Δ.
- R3 (Q3): the γ = √(8/3) values are conditional statements, hypothesis `dGamma (√(8/3)) = 4`, under
  distinct names.
- R4 (Q4): Thm 2.9 is in scope, o(1) clauses as explicit rate functions with the stated dependencies.

## AUTO decisions

- AUTO-1 (2026-12-09): non-module project, base pins `v4.34.0-rc2` / Mathlib `a4c8ef0a` (the base and the
  KPZ formalization are not modular; same as the KPZ campaign).

## Source errata

- Bibliography: [MWW16] is arXiv:1401.0217 (not 1401.0218); [DS11] is arXiv:0808.1560 (not 1206.0212).
  Pinned sources use the correct IDs.
