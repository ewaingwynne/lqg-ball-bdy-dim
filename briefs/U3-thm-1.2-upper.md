# Packet U3: Lemma 2.8 and the Thm 1.2 upper bounds (seal `thm_1_2_empty` and the four `thm_1_2_*_ae_le`)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588, Lemma 2.8 (`source/paper.txt` L912–L946) and "Proof of Theorem 1.2, upper bound"
(L949–~L1010; read to its end). Read `review/source-audit/S1.md` **S1-30** (Lemma 2.8 as printed covers the wrong set; the
unique repair makes it deterministic, for every ω and every X ⊆ ℂ, any α < Q) and the S1 findings cited in the Thm 1.2 proof
(grep `Thm 1.2`, `2.35`–`2.39`, `S1-07`). Graph nodes in `DEPGRAPH.md`: `lem:2.8` and `lem:2.8#*`
(`#X-alpha-delta`, `#recentre`, `#cover-estimate`, `#limit`), `thm:1.2.empty`, `thm:1.2#interval-in-range`,
`thm:1.2#proof-upper-*` (`-reduce`, `-step2`, `-step3-count`, `-euclid`, `-euclid-total`, `-quantum`), `aux:thick-mono`.
Read `review/plans/M4-frontier-notes.md`.

## Frozen targets (read-only; DRAFT_SORRY — do not import them) and their providers (empty stubs you own)
`LQGBallBdyDim/Frozen/Anchors/<name>.lean` → provider `LQGBallBdyDim/Internal/Anchors/<name>.lean`, for
`thm_1_2_empty`, `thm_1_2_euclid_metric_ae_le`, `thm_1_2_euclid_both_ae_le`, `thm_1_2_quantum_metric_ae_le`,
`thm_1_2_quantum_both_ae_le`. Each provider: `theorem LQGBallBdyDim.Internal.<name>` with **exactly** the binders and
conclusion of the frozen theorem (copy byte-for-byte except name/namespace; keep the stub's header docstring).
Note the quantum exponent `(2 − α²/2)/(ξ(Q−α)) − 1` = (Euclid exponent)/(ξ(Q−α)); the `both` sets add
`LQGMetricKPZ.thickPts (H · · ω) α` (a subset, so `both` follows from `metric` by monotonicity of `dimH`/`dimQ`).

## Landed inputs (import; do not modify) — the Thm 1.1 upper bound (U2, audited) is the template
- `Internal/Sec2/Upper/{Final,Euclid,Quantum,CoverSum,Scales,CoverLemmas}.lean`: `upper_euclid`, `upper_quantum`,
  `ballBdy_eq_iUnion`, `annV`/`annK` (reduction to bounded V ⊂ ℂ∖{0}), `ae_dimH_ballBdy_inter_le_add`,
  `dimH_le_of_covers_tendsto`, `ae_eventually_lt_of_lintegral_le`, lattice covers (`latticePt`, `latticeBox`,
  `card_latticeBox_le`, `exists_latticePt`), `ae_eventually_holderEvent`, `coverSum`/`lintegral_coverSum_le`,
  `ae_dimQ_ballBdy_inter_le`, `quantum_H_pos`.
- `Internal/Sec2/Prop22.lean`: `prop_2_2` (one-point bound for E^α_ε(z)); `Internal/Sec2/Prop27.lean` (grid in α).
- `Internal/Sec2/OnePointEvent.lean`: `onePointEvent`, `lemma_2_1`, `measurable_supDistBall`, `measurableSet_onePointEvent`.
- `Internal/Foundations/{BallBdy,Thick,Params}.lean` (dimension monotonicity, parameter facts), `Frozen/Defs/*`
  (`metricThickPts`, `supDistBall`, `ballBdy` — read their exact definitions), KPZ `LQGMetricKPZ.dimQ` and its ball-content
  bridge (`Infrastructure/BallContent.lean`, `Internal/KPZ/LowerCover.lean`).

## Route (graph; correct it if wrong)
1. **Lemma 2.8, deterministic** (S1-30 repair): for every `D : ContMetric` (or `D (h ω)`; take what `dimQ` needs), every
   `X ⊆ ℂ`, every α with ξ(Q−α) > 0: `dimQ D (X ∩ metricThickPts γ D α) ≤ dimH (X ∩ metricThickPts γ D α) / ξ(Q−α)` (state it
   in `ℝ≥0∞`, careful with `ofReal` and division; handle `dimH = 0`). X^α(δ) := {z ∈ X ∩ T̂^α : S_r(z) ∈ band ∀ r ≤ δ}.
2. **Thm 1.2 upper, Euclidean** (`thm:1.2#proof-upper-*`): reduce to `annV n`; T̂^α(δ) as in (2.36); step 2 (ε small, z with
   B_ε(z) ∩ ∂B_s ∩ T̂^α(δ) ≠ ∅ ⇒ E^α_{2ε}(z), via `lemma_2_1`); step 3: lattice cover + `prop_2_2` + Markov/subsequence ⇒
   `dimH ≤ 2 − ξ(Q−α) − α²/2 + o_ζ(1)`, and for α outside the interval the exponent is negative ⇒ the set is a.s. empty
   (`thm_1_2_empty`; the expected count → 0). Reuse the U2 machinery rather than re-proving it; generalize a U2 lemma by
   adding a new lemma beside it (do not edit U2 files except to add declarations at the end if unavoidable — prefer new files).
3. **Quantum**: Lemma 2.8 + Euclidean bound. **both**: monotonicity. Fill the five providers.
Put new files under `LQGBallBdyDim/Internal/Sec2/Thm12Upper/` (≤ 1500 lines each).

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker (Section 6) builds in the same project; do not touch `Internal/Sec6/`, never `lake clean`.
- Use the full budget; land 1 → 2 → 3, each file compiling. If providers cannot be closed, land everything below them with
  exact statements and report what remains.
- For the providers: `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Internal.Anchors.<name> LQGBallBdyDim.Internal.<name>`.
- Report per hard rule 10: files changed, approach, exact commands and output, `#print axioms` for each new public theorem,
  the exact Lean statement of anything left unproved, base/KPZ theorems used (hard rule 13).
