# AU-6: seal audit of the 5 Theorem 1.1 anchors

Auditor: fresh, refute-first (read-only). Targets: `thm_1_1_euclid_lower`, `thm_1_1_quantum_lower`, `thm_1_1_euclid`,
`thm_1_1_quantum`, `thm_1_1_sqrt83_of_dGamma`. All five: manifest state SEALED (manifest AUTHOR_APPROVED), kind theorem,
path `LQGBallBdyDim/Frozen/Anchors/<name>.lean`, export `LQGBallBdyDim.<name>`, provider `LQGBallBdyDim.Internal.<name>`.

## Binder table (identical shape for all five; the statements have no excess binders)
| Binder | Bin | Citation |
|---|---|---|
| hγ0 : 0<γ, hγ2 : γ<2 | SOURCE | paper.txt L193-210 (γ in (0,2)); sqrt83: derived inside the provider |
| D, hD : IsStrongLQGMetric γ D | SOURCE | the LQG metric of Thm 1.1 (base statement layer) |
| Ω, P, IsProbabilityMeasure, h, hh : IsNormalizedWPGFF h P | SOURCE | whole-plane GFF normalised at the unit circle (paper.txt L187-190) |
| s, hs : 0<s | SOURCE | "for each s>0" |
| Δ, hΔ : Δ < value (lower anchors only) | RULED | R2 (companion form) |
| hd : dGamma √(8/3) = 4 (sqrt83 only) | RULED | R3 |

EXCESS count: 0 for every target (SOURCE 8 / RULED 0-2 binders; TYPING 0; STANDING 0).

## Per-target checks
| Check | euclid_lower | quantum_lower | euclid | quantum | sqrt83_of_dGamma |
|---|---|---|---|---|---|
| Bytes (only proof body changed to `by exact <provider> ...`) | PASS | PASS | PASS | PASS | PASS |
| Statement vs source and rulings | PASS | PASS | PASS | PASS | PASS |
| Provider type identity, no hidden hypothesis | PASS | PASS | PASS | PASS | PASS |
| Chain non-triviality | PASS | PASS | PASS | PASS | PASS |
| Axioms | PASS | PASS | PASS | PASS | PASS |
| Quarantine | PASS | PASS | PASS | PASS | PASS |

### Evidence
- **Bytes.** `git show 83cc710 -- LQGBallBdyDim/Frozen` shows exactly one changed line per anchor (`by sorry` ->
  `by exact LQGBallBdyDim.Internal.<name> ...`), inside the FROZEN_ANCHOR_PROOF markers. `tools/check.sh --quick`: "FROZEN-ANCHOR
  GUARD OK ... ALL CHECKS PASSED".
- **Statement.** Euclidean value `2 - ξQ + ξ²/2` and quantum `d_γ - 1` match (1.6). Provider lemmas `euclid_exponent_eq`
  (`2-ξ(Q-ξ)-ξ²/2 = 2-ξQ+ξ²/2`, ring) and `quantum_exponent_eq_dGamma` (`(2-γ²/2)/(ξ(Q-γ)) - 1 = d_γ-1`, using
  `ξ d_γ = γ`, `d_γ>2`) check the Thm 1.2 specialisation at α=ξ and α=γ. Hand-check at √(8/3) with d_γ=4: ξ=1/√6, Q=5/√6,
  `2 - 5/6 + 1/12 = 5/4`, `d_γ-1 = 3`; Lean `euclid_value_sqrt83` proves it. Quantifier order: `∃ E, MeasurableSet E ∧ 0 < P E ∧ ∀ ω ∈ E, ...`
  after `Δ < value` (R2); ess-sup is the frozen `esssupP` (sSup {x | 0 < P{x ≤ X}} in ℝ≥0∞, literal (1.5), R2). The sqrt83
  quantum value is `= 3` in ℝ≥0∞, euclid `ofReal (5/4)`; the d_γ=4 hypothesis is R3. The α-interval is open
  (`Ioo (ξ ± √(4-2ξQ+ξ²))`); `xi_gamma_mem_interval` (sealed-anchor provider) proves ξ and γ lie in it.
  Frozen defs consistent with the sealed upper companions: `ballBdy` = frontier of {w | D(0,w) < s}; `dimQ D X = dimH (D.pt '' X)`;
  `thickPts`; `metricThickPts` (log supDistBall / log ε -> ξ(Q-α)); same names in `thm_1_1_*_ae_le`.
- **Provider type identity.** Each provider theorem is textually identical to its anchor (same binders, same type). Proofs:
  lower anchors use `thm_1_1_*_lower_of` (monotonicity of dimH / dimQ under `∩ metricThickPts`) fed by
  `thm_1_2_*_metric_lower_proof` at α=ξ / α=γ; ess-sup anchors use `esssupP_eq_ofReal_of_bounds` with the sealed `_ae_le` anchors
  and the lower bound; sqrt83 combines both ess-sup results plus `euclid_value_sqrt83`. The `hlower` hypotheses of the `_of` helpers
  are applied to concrete sealed-chain terms, so nothing extra remains in the anchor type.
- **Chain non-triviality.** `thm_1_2_*_lower_proof` (Close/Thm12Lower.lean) -> `prop_5_20` (Close/Prop520.lean), which is
  unconditional (its only inputs are the Thm 1.2 premises) and is proved from `prop_5_19_witness` (Close/Prop519Final.lean) with the
  two-point hypothesis `htwo` discharged by `htwo_of_prop52_pkg` and `section4_package` (Sec6/Sec64/Prop48Final.lean, a proved theorem;
  `Prop48Lower` is the nontrivial inequality (4.11), `∃ b>0, ofReal b ≤ P(...)`; there is no `True`-like package). `calGn = En ∩ Gzn`
  with `Gzn = {D(0, B_{ε_n}(z)) ∈ [s, s+ε_n^β]}` (genuinely constrains the metric distance), `frostmanPerfectPts = perfectSet
  (frostmanLattice) ...` = ⋂_N closure ⋃_{n≥N} goodPts, lattice `(ε_{n-3}ℤ²) ∩ B̄_{ε_6}(z₀)` (S3-13), nonvacuous. `lemma_5_18`
  (Final/Lemma518.lean) states `∀ᵐ ω, frostmanPerfectPts ... ⊆ ballBdy ∩ thickPts ∩ metricThickPts`, exactly the required
  triple intersection. `prop_5_20` returns a closed `X ⊆ ballBdy ∩ thickPts ∩ metricThickPts` with `ofReal Δ ≤ dimH X`, so
  emptiness would contradict the bound for Δ>0. Quantum case uses the sealed KPZ `prop_2_5` (R1) on the closed X; checked as a term in
  `thm_1_2_quantum_both_lower_proof`. No definition in the chain makes a lower bound trivial (the 23 Prop-valued defs in Internal were
  skimmed; the load-bearing ones, `Prop48Lower`, `PairKernelBound`, `CircReg`, `OkAnn`, `OkRadius`, are source predicates).
- **Axioms.** `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Frozen.Anchors.<name> LQGBallBdyDim.<name>` for all five:
  `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`. Grep of `LQGBallBdyDim/` for sorry/admit/native_decide/
  implemented_by/unsafe/opaque, line-initial `axiom`, maxHeartbeats, `@[extern]`: no hits.
- **Quarantine.** The only importers of the five anchors/providers are the anchors themselves (anchor imports its own provider). The chain
  module `Internal/Assembly/Thm11OfLower.lean` imports only the sealed `thm_1_1_*_ae_le` anchors,
  `xi_gamma_mem_interval`; no DRAFT_SORRY anchors remain (all manifest entries inspected for the five are SEALED).

## Notes (non-blocking)
- `prop_5_19_witness_of_htwo` / `*_of_htwo` helper names are conditional helpers with distinct names, as required; the unconditional
  `prop_5_19_witness` supplies `htwo`.
- Not re-audited: the pre-approved frozen definitions (accepted in AU-2/AU-3); S3 repairs (m>=5, (5.48), sign in 5.20, α in I) appear in the chain
  as stated (lattice with ε_{n-3}, `prop_5_20` sign `2 - α²/2 - ξ(Q-α)`, interval `Ioo`).

## Overall verdicts
- thm_1_1_euclid_lower: ACCEPT
- thm_1_1_quantum_lower: ACCEPT
- thm_1_1_euclid: ACCEPT
- thm_1_1_quantum: ACCEPT
- thm_1_1_sqrt83_of_dGamma: ACCEPT
