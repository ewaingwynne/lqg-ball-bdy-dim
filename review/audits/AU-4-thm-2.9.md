# AU-4: fresh seal audit of Thm 2.9 (`thm_2_9_alpha`, `thm_2_9_full`, `thm_2_9_hyp_satisfiable`)

Auditor: fresh, refute-first. Source: paper.txt L1027-L1099; rulings R6, R7 (ERRATA.md), approvals M1-M2.md; S1-31..S1-39.
Commit audited: 3c7c512 (HEAD 0e38747). Read-only except this report.

## Bytes
PASS (all 3). `git show 3c7c512 -- LQGBallBdyDim/Frozen`: exactly one changed line per file, `by sorry` ->
`by exact LQGBallBdyDim.Internal.<name> ...` (3 files, 3+/3-). `tools/check.sh --quick`: FROZEN-ANCHOR GUARD OK, ALL CHECKS PASSED.

## Statement vs source and rulings (binder/bin analysis)
Binders of `thm_2_9_alpha`: hγ0, hγ2 (TYPING/STANDING: γ in (0,2), source setting); hD (STANDING: strong LQG metric); P, prob. measure, h, hh
(STANDING: normalised whole-plane GFF); F, hFm (SOURCE: events F^ε(z), measurability = R4/S1-32); q, hq (SOURCE: non-negative exponents q_α on [-2,2]);
h1 (SOURCE: hypothesis 1, (2.41)); h2 (SOURCE: hypothesis 2); s, hs (SOURCE: s>0); α (SOURCE; R6 order `∀ α, ∀ᵐ ω`).
Counts: SOURCE 7 groups, STANDING 3, TYPING 1, RULED 1 (R6 quantifier order; also R4 for F), EXCESS 0. `thm_2_9_full`: same, no α; h1 uses
the α-uniform rζ (RULED R7, strengthened hypothesis, author-approved) ; EXCESS 0. `thm_2_9_hyp_satisfiable`: only standing binders; EXCESS 0.
- h1: per-α `∃ rζ` (alpha) matches "rate of o_ζ depends only on α, γ"; rε chosen after ζ and V (matches "depends on V, α, ζ, γ"), uniform in z.
  full: `∃ rζ` before `∀ α` (R7). Band `[ε^{ξ(Q-α)+ζ}, ε^{ξ(Q-α)-ζ}]` on `supDistBall` = sup over u,v in B_ε(z) (def checked, matches (1.10)/(2.1)). Bound `ε^{α²/2+q α+rζ+rε}`. PASS.
- h2: `AEEventIn P (fieldSigmaClosed h Uᶜ) (h⁻¹' F ε z)` = "a.s. determined by h|_{ℂ∖U}" (defs read: `∃ G measurable in the σ-algebra, E =ᵐ G`; fieldSigmaClosed = ⨅_ε σ(h|_{N_ε(Kᶜ..)}) ). U open, 0∈U, positive distance from V, ε₀ depending on V. PASS.
- Conclusions: `max 0 (2 - ξ(Q-α) - α²/2 - q α)` and `max 0 ((2-α²/2-qα)/(ξ(Q-α)) - 1)`, dimH and KPZ `dimQ`; full: `max 0 (⨆ α : Icc (-2) 2, ...)` (sup over [-2,2], both displays). Match (2.43)/(2.44). PASS.
  Remark: Lean `⨆` over `Icc` in ℝ is the genuine sup (bounded above: continuous on a compact interval is not assumed for q, but if q is unbounded above the ⨆ of an unbounded real family is junk 0, still ≤ the `max 0`; this junk value is harmless only in the sense of giving a weaker-or-equal claim since `max 0 _ ≥ 0`... note: if the family is unbounded above, `⨆ = 0` and the claim would be the strictly stronger "dim ≤ 0"? Here q ≥ 0 so each term ≤ 2 + ... is bounded above by 2 - ξ(Q-α) - α²/2 ≤ 2, so the family IS bounded above for the first display; second display term (2-α²/2-q)/(ξ(Q-α)) -1 ≤ 2/(ξ(Q-2)) bounded). No junk. PASS.
- `genBdySet`: z ∈ ∂B_s (`ballBdy` = frontier{D(0,w)<s}) ∧ ∃ ε>0, ∀ rational r∈(0,ε), ∀ w∈ℚ², w∈B_r(z) → F^r(w) (field h ∈ F r (ratPt w)); `ratPt` = (q1,q2)∈ℂ. Matches (2.42) literally. PASS.
- `metricThickPts` = {z : log sup_{B_ε(z)}D / log ε → ξ(Q-α) as ε→0+}; matches T̂^α (1.10). `dimQ` = KPZ frozen def (reused). PASS.
- R6: α∉[-2,2] is handled (q only constrained on [-2,2]): proof shows T̂^α ∩ ∂B_s = ∅ a.s. (`ae_metricThickPts_inter_annV_empty`), not a hypothesis. PASS.

## Non-vacuity (target 3)
PASS. `thm_2_9_hyp_satisfiable` (F=univ, q=0) states exactly the h1 (α-uniform) and h2 package of `thm_2_9_full` (and implies the per-α h1). Witness rζ ζ = -(rateZeta γ ζ - ζ), continuous with value 0 at 0 (`tendsto_neg_rateZeta_sub`), so → 0 as ζ→0⁺; rε from `exists_rate_of_eta` (rε→0) built from `lemma_2_6_G` (Lemma 2.3-type tail bound); h2 with U = B_r(0), r half the distance from 0 to V. Honest, not degenerate.
Transient check (scratchpad, deleted/outside project; compiled with `lake env lean`): composing `thm_2_9_hyp_satisfiable` with `thm_2_9_full` at F=univ,q=0 gives
`∀ᵐ ω, dimH (genBdySet (D (h ω)) s univ (h ω)) ≤ ofReal (max 0 (⨆ α, 2 - ξ(Q-α) - α²/2 - 0))` (the Thm 1.1-type upper bound for ∂B_s; genBdySet with F=univ is ∂B_s). Also `thm_2_9_alpha` applied to the package (extracting the per-α h1 from the uniform one). Both elaborate; `#print axioms thm_2_9_alpha` = propext, Classical.choice, Quot.sound.

## Provider chain
PASS. No hypothesis smuggling: the provider `Internal.thm_2_9_*` has literally the frozen type (diffed); helper chain (Thm29/*.lean, 17 files, 2013 lines) is sorry/axiom-free and the frozen export's axiom closure is clean, so any helper Prop hypotheses were discharged; no conditional base/KPZ theorem with open Prop nodes can survive (hard rule 13, axioms clean). Unused hypotheses (h2 positive-distance clause, `hq` in alpha) only strengthen the result (hypotheses may be dropped for a stronger theorem; it is a conjunction-weakening of the assumptions). F-invariance (`Invariance.lean` `shift_inv_ae`): from `AEEventIn ... (fieldSigmaClosed h Uᶜ)` it takes G in σ(h|_W) with W = (r/4)-neighbourhood of Uᶜ, writes G = h⁻¹' B' with B' = restrictTo W⁻¹' B, proves `restrictTo W (h + xφ) = restrictTo W h` since φ vanishes on W (support in B_{r/2}(0), B_r(0)⊆U, distance argument checked), and transfers the null set `A Δ B'` to the shifted field by absolute continuity (Lemma A.2, `map_randomShift_absolutelyContinuous`). Concludes `∀ᵐ (ω,x), h+xφ ∈ A ↔ h ∈ A`. This is a real derivation of the paper's claim. Also circle average of φ is 0 on the unit circle (hφ), as required by S1-35.

## Axioms
PASS. `leanprobe axioms` on all three exports: ["propext","Classical.choice","Quot.sound"], nonstandard []. Grep of Internal/Sec2/Thm29 and the three provider files for `sorry|axiom|opaque|native_decide|implemented_by|unsafe|maxHeartbeats|admit`: no hits.

## Quarantine
PASS. Transitive closure of project imports from the three providers: 53 modules; none is a DRAFT_SORRY anchor or provider (all 13 DRAFT anchors are thm_1_1_*/thm_1_2_*); the only Internal.Anchors/Frozen.Anchors modules in the closure are the three provider modules themselves. No file outside Frozen/Anchors and Internal/Anchors imports `Internal.Anchors.*` or `Frozen.Anchors.*`.

## Overall
- thm.thm_2_9_alpha.v1: ACCEPT
- thm.thm_2_9_full.v1: ACCEPT
- thm.thm_2_9_hyp_satisfiable.v1: ACCEPT
