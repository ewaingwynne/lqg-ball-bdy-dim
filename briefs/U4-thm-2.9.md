# Packet U4: Prop 2.10 and Thm 2.9 (seal `thm_2_9_alpha`, `thm_2_9_full`, `thm_2_9_hyp_satisfiable`)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588, §2.3: Theorem 2.9 (`source/paper.txt` L1027–L1072), Prop 2.10 and the adaptation
(L1073–L1099). Rulings R6 (Thm 2.9 (2.43) is "∀ α, ∀ᵐ ω") and R7 ((2.44) under an α-uniform rate `rζ`) in `ERRATA.md`; read
`review/source-audit/S1.md` **S1-31 … S1-39** (Prop 2.10 slack, F-invariance under adding Xφ with φ supported in U, the
rational construction of the generalized boundary set, q only on [−2,2], non-vacuity). Graph nodes in `DEPGRAPH.md`: `prop:2.10`
and `prop:2.10#*`, `thm:2.9.alpha`, `thm:2.9.full`, `thm:2.9#*`, `aux:thm2.9-nonvacuity` and `#h1-from-lem2.3`, `#h2-trivial`.
Read `review/plans/M4-frontier-notes.md`.

## Frozen targets (read-only; DRAFT_SORRY — do not import them) and their providers (empty stubs you own)
`LQGBallBdyDim/Frozen/Anchors/<name>.lean` → provider `LQGBallBdyDim/Internal/Anchors/<name>.lean`, for `thm_2_9_alpha`,
`thm_2_9_full`, `thm_2_9_hyp_satisfiable`. Each provider: `theorem LQGBallBdyDim.Internal.<name>` with **exactly** the binders
and conclusion of the frozen theorem (copy byte-for-byte except name/namespace; keep the stub's header docstring). Read the
frozen def `LQGBallBdyDim/Frozen/Defs/GenBdySet.lean` (`genBdySet`, rational points `ratPt`) and the base
`Blueprint.AEEventIn`, `Blueprint.fieldSigmaClosed` (in `.lake/packages/lean-formalizations/LQGMetric/Blueprint/`).

## Landed inputs (import; do not modify) — the Thm 1.1 / 1.2 upper bounds are the templates (both audited/sealed)
- `Internal/Sec2/Upper/*` (U2: lattice covers, `coverSum`, Markov/subsequence, `dimH_le_of_covers_tendsto`, `annV`/`annK`,
  quantum moment sum, `ae_eventually_holderEvent`), `Internal/Sec2/Prop27.lean` (α-grid `gridAlpha`, `gridN`,
  `exists_grid_index`, `worstEvent`, `lemma_2_7_det`, `prop_2_7_moment`, `prop_2_7_prob`).
- `Internal/Sec2/Thm12Upper/*` (U3: `dimQ_inter_metricThickPts_le` = Lemma 2.8 deterministic, `step2_event`,
  `ae_card_active_lt`, `ae_cover_active`, `ae_dimH_band_le`, `ae_band_empty`, the α ∉ [−2,2] emptiness).
- `Internal/Sec2/Prop22.lean` (`prop_2_2`: its RN step with the random shift `X φ` is the model for Prop 2.10:
  `measure_le_rpow_randomShift`, `exists_bump_phi`), `Internal/Sec2/Lemma26.lean` (`lemma_2_6`), `Lemma24.lean`,
  `OriginGapMoment.lean`, `OnePointEvent.lean` (`lemma_2_1`), `Lemma23Upper.lean`/`Lemma23Lower.lean` (`lemma_2_3_upper`,
  `lemma_2_3_lower`: P[S_ε(z) in band] bounds, η-form, uniform over z ∈ K).
- `Infrastructure/GFF/CameronMartin*.lean` (Lemma A.2), `Infrastructure/EssSup.lean`, `Internal/Foundations/*`.

## Route (graph; correct it if wrong)
1. **Prop 2.10** (`prop:2.10#*`): the one-point bound for `{h ∈ F^ε(z)} ∩ E^α_ε(z)` with exponent `α²/2 + q(α) + ξ(Q−α) − …`
   as in the paper: short-range/long-range split as in Prop 2.2, the RN transfer for `h + Xφ` with φ supported in U (from h2),
   F-invariance `F^ε(z; h + Xφ) = F^ε(z)` a.s. from `AEEventIn … (fieldSigmaClosed h Uᶜ)` (S1-31(ii), S1-32). Note h1 bounds
   `P[h ∈ F ∧ S_ε(z) ∈ band]`; check how the paper combines it with the Lemma 2.6 bound.
2. **Thm 2.9, fixed α** (`thm:2.9#fixed-alpha-*`, `#step2-rational`, `#reductions`, `#alpha-large`): `genBdySet` ∩ T̂^α,
   the rational-point Step 2 (S1-36), the Euclidean count and Lemma 2.8 for the quantum part; `max 0` handles negative
   exponents (empty set ⇒ dim 0). α ∉ [−2,2]: T̂^α ∩ ∂B_s = ∅ a.s. (reuse U3). This gives `thm_2_9_alpha` (R6: ∀ α, ∀ᵐ).
3. **Thm 2.9, full** (`thm:2.9#grid-containment`, `#sup-grid-*`, `#quantum-moment-F`): the α-uniform rate `rζ` (R7) and the
   grid of Prop 2.7 give the sup over α ∈ [−2,2] without fixing α; the quantum part via the moment sum as in U2.
4. **Non-vacuity** (`aux:thm2.9-nonvacuity`): F = univ, q = 0. h2 is trivial (preimage of univ is univ; `AEEventIn` of univ).
   h1 needs `P[S_ε(z) ∈ band] ≤ ε^{α²/2 + rζ(ζ) + rε(ε)}` with `rζ` independent of α ∈ [−2,2] and `rε` depending on (α, ζ, V):
   from `lemma_2_3_upper`/`lemma_2_3_lower` (check their uniformity in α; if the η-form is uniform over α ∈ [−2,2], take
   `rζ ζ := c·ζ`-type rate; otherwise prove the needed uniformity by compactness of [−2,2] and monotonicity in α of the band).
Put new files under `LQGBallBdyDim/Internal/Sec2/Thm29/` (≤ 1500 lines each). Land 1 → 4; step 4 is independent — if 1–3
stall, still land 4 and its provider.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker (Section 6) builds in the same project: do not touch `Internal/Sec6/`, never `lake clean`.
- Use the full budget. If a provider cannot be closed, land everything below it with exact statements and report what remains.
- For the providers: `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Internal.Anchors.<name> LQGBallBdyDim.Internal.<name>`.
- Report per hard rule 10: files changed, approach, exact commands and output, `#print axioms` for each new public theorem,
  the exact Lean statement of anything left unproved, base/KPZ theorems used (hard rule 13).
