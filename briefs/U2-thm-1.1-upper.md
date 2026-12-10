# Packet U2: Prop 2.2, Prop 2.7 and the Thm 1.1 upper bounds (seal `thm_1_1_euclid_ae_le`, `thm_1_1_quantum_ae_le`)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588, Prop 2.2 (`source/paper.txt` L510–L520, proof L764–L795), Prop 2.7 (L804–L852), proof of the
Thm 1.1 upper bound (L853–L908); TeX roughly L500–L520, L735–L870. Read `review/source-audit/S1.md` **S1-14, S1-23, S1-24,
S1-26 … S1-29** (and the findings they cite), **S1-41, S1-42**. Graph nodes (read them in `DEPGRAPH.md`): `prop:2.2` and
`prop:2.2#*`, `prop:2.7` and `prop:2.7#*` (`#discretize`, `#bound-2.24`, `#bound-2.25`), `thm:1.1#proof-upper-euclid`,
`thm:1.1#proof-upper-quantum` and every `thm:1.1#proof-upper-*` step (`-reduce`, `-cover-Z`, `-euclid-count`, `-euclid-markov`,
`-quantum-sum`, `-quantum-p-choice`, `-quantum-markov`, `-subsequence`), `eq:2.23#prob-one`. Read
`review/plans/M4-frontier-notes.md`.

## Frozen targets (read-only; DRAFT_SORRY — do not import them) and their providers (empty stubs you own)
- `LQGBallBdyDim/Frozen/Anchors/thm_1_1_euclid_ae_le.lean` → provider `LQGBallBdyDim/Internal/Anchors/thm_1_1_euclid_ae_le.lean`
- `LQGBallBdyDim/Frozen/Anchors/thm_1_1_quantum_ae_le.lean` → provider `LQGBallBdyDim/Internal/Anchors/thm_1_1_quantum_ae_le.lean`
Each provider: `theorem LQGBallBdyDim.Internal.<name>` with **exactly** the binders and conclusion of the frozen theorem (copy
byte-for-byte except name/namespace; keep the stub's header docstring). Conclusions: a.s.
`dimH (ballBdy (D (h ω)) s) ≤ ofReal (2 − ξQ + ξ²/2)` and `LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s) ≤ ofReal (d_γ − 1)`.

## Landed inputs (import; do not modify)
- `Internal/Sec2/OnePointEvent.lean`: `onePointEvent` (E^α_ε(z), a set of fields), `holderEvent` (repaired 𝓗^ε),
  `measurableSet_onePointEvent`, `measurable_supDistBall`, `lemma_2_1` (B_ε(z) ∩ ∂B_s ≠ ∅ and S_ε(z) in range ⇒ E^α_ε(z)).
- `Internal/Sec2/HolderEventProb.lean`: `tendsto_measure_holderEvent` (P[𝓗^ε] → 1; outer measure).
- `Internal/Sec2/Lemma23Upper.lean`, `Lemma23Lower.lean`: `lemma_2_3_upper` (α ∈ [0,2]), `lemma_2_3_lower` (α < 0) — η-form
  ("for every η > 0 there is ε₀, uniform over spaces, fields, z ∈ K"), with a constant c.
- `Internal/Sec2/Lemma26.lean`: `lemma_2_6` (bound for `P⊗U[E^α_ε(z; h + Xφ)]`, X uniform on [0,1]; rate `rateZeta γ ζ`),
  `lemma_2_6_G`, `weyl_cmp`, `supDistBall_cmp`.
- `Internal/Sec2/OriginGapMoment.lean`: `originGap_inv_moment`; `Internal/Sec2/Lemma24.lean`: `lemma_2_4_ae_prod`, `originGap`.
- `Infrastructure/GFF/CameronMartin*.lean`: Lemma A.2 on `DistC` — `measure_addFun_smul_le_rpow_of_abs_le`,
  `measure_le_rpow_addFun_smul_of_abs_le`, `measure_randomShift_le_rpow` (Hölder transfer `P[h ∈ A] ≤ C P⊗U[h + Xφ ∈ A]^{1−1/p}`
  and its reverse), mutual absolute continuity, `circleAverage_testCont_eq_zero_of_sphere`.
- `Infrastructure/EssSup.lean`, `Internal/Foundations/{BallBdy,Thick,Params}.lean` (`ae_ballBdy_eq_sphere`,
  `ae_isCompact_ballBdy`, parameter facts incl. d_γ > 2, `two_sub_xiQ_add_sq_pos`, `d_sub_one_pos`).
- KPZ: `LQGMetricKPZ.dimQ`, `Infrastructure/BallContent.lean` (ball covers ↔ `dimH`), `Internal/KPZ/LowerCover.lean`
  (`dimH_le_of_covers`, `exists_ball_cover_centres`) — the covering-to-dimension passage; KPZ's Thm 1.5 upper bound
  (`Internal/Sec3` or similar: grep `dimQ` upper bounds) is a close template for the quantum part.

## Route (graph; correct it if wrong)
1. **Prop 2.2** (`prop:2.2`): P[E^α_ε(z)] ≤ ε^{α²/2 + ξ(Q−α)… − o(1)} (read the node for the exact exponent and the ε, z
   uniformity) — RN step (Lemma A.2 Hölder transfer with the bump φ of `def:bump-phi`, S1-23/S1-24), Lemma 2.6, the origin-gap
   moments (S1-42). Phrase the o(1) as η-form like U1.
2. **Prop 2.7** (`prop:2.7`): the "worst case α" counting: discretize α (`#discretize`), and the two bounds (2.24)
   (Euclidean: expected number of ε-balls meeting ∂B_s with S_ε in range, on 𝓗^ε) and (2.25) (quantum: moment sum).
3. **Thm 1.1 upper** (`thm:1.1#proof-upper-euclid`, `-quantum`): reduce to bounded V ⊂ ℂ∖{0} (countable union), cover by
   Z^ε (`-cover-Z`), Markov + Borel–Cantelli/subsequence (`-subsequence`), passage from covers to `dimH` / `dimQ`, the
   p-choice for the quantum sum (needs d_γ > 1, `Params`). Then fill the two providers.

## Process
- Compile with `lake env lean <file>`; build with `lake build <Module>`; `df -h ~` first. Put new files under
  `LQGBallBdyDim/Internal/Sec2/` (and `Internal/Sec2/Upper/` if many).
- Use the full budget; land 1 → 2 → 3, each file compiling; do not stop after one helper. If the providers cannot be closed,
  land everything below them with exact statements and report what remains.
- For the providers: `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Internal.Anchors.<name> LQGBallBdyDim.Internal.<name>`.
- Report per hard rule 10: files changed, approach, exact commands and output, `#print axioms` for each new public theorem,
  the exact Lean statement of anything left unproved, base/KPZ theorems used (hard rule 13).
