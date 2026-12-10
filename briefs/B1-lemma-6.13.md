# Packet B1: Lemma 6.13 (Brownian estimate for the radial event `E^∘_{z,j}`)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: (6.32)–(6.33) and Lemma 6.13 (`source/paper.txt` ~L3655–L3680). Audit `review/source-audit/S2.md` **S2-G10** and
**S2-T8** (the target of the Gaussian window must be the correct one, including the `|α| log 3` offset from measuring from
radius ε_{j−1}/3). Scales: AUTO-3 (`ERRATA.md`) — ε_{j−1}/ε_j = j + 18 for j ≥ 1, so t_j := log(ε_{j−1}/(18 ε_j)) and
`logGap j = log(ε_{j−1}/ε_j)` (see `Internal/Sec4/Scales.lean`, `ScalesAsymp.lean`). Lean event: `Ecirc` in
`LQGBallBdyDim/Internal/Sec6/Sec64/Defs.lean` (rational radii in [6ε_j, ε_{j−1}/3]).

## Target (new files under `LQGBallBdyDim/Internal/Sec6/Sec64/`, ≤ 1500 lines each)
`lemma_6_13`: for γ ∈ (0,2), α ∈ ℝ, there is A₀(α) such that for A ≥ A₀ there is a rate `o : ℕ → ℝ`, `o j → 0`, with
`P (h ⁻¹' Ecirc p z j) ≥ (ε_j/ε_{j−1})^{α²/2 + o j}` for all z ∈ ℂ and j ≥ 1 (h normalized whole-plane GFF; state it for
`IsWholePlaneGFF` if the normalisation is irrelevant — the event only uses circle-average increments around z).

## Suggested elementary route (no Girsanov, no reflection principle needed)
1. **BM structure.** `t ↦ h_{(ε_{j−1}/3) e^{−t}}(z) − h_{ε_{j−1}/3}(z)` is a standard BM (base `CircleAvg.isPreBrownianReal_circleAvg`
   and related facts; `Internal/Sec6/Lemma67.lean` uses them; translation invariance `Internal/Sec6/Lemma63Version.lean`).
   You only need: for finitely many times 0 < t₁ < … < t_n ≤ T the increments are independent centred Gaussians with
   variances t_{i+1} − t_i (the event is an intersection over countably many rational radii — prove the bound for each finite
   sub-family uniformly and pass to the limit by continuity from above of the measure).
2. **Window.** With T := log(ε_{j−1}/(18ε_j)) (radius 6ε_j), B_T ~ N(0,T): `P[|B_T − α T| ≤ 1] ≥ c e^{−α²T/2}/√T`
   (Gaussian density lower bound on an interval of length 2).
3. **Bridge decomposition.** `W_s := B_s − (s/T) B_T` is independent of B_T (jointly Gaussian, zero covariance; finite
   families suffice). On `{|B_T − αT| ≤ 1}`, `|B_s − α s| ≤ |W_s| + 1`.
4. **Bridge sup.** `P[max_i |W_{t_i}| > x] ≤ P[max |B_{t_i}| > x/2] + P[|B_T| > x/2] ≤ C T / x²` by Doob's maximal
   inequality for the Gaussian random walk (`MeasureTheory.maximal_ineq` / submartingale Doob in Mathlib) and Chebyshev;
   with x = A logGap^{3/4} − 1 − |α| log 3 ≥ ½ A T^{3/4} this is ≤ 4C/(A² T^{1/2}) ≤ ½ for A ≥ A₀(α) (and all j ≥ j₀; small j
   are finitely many and get absorbed into the rate o j using positivity of each probability).
5. Independence of W and B_T gives `P[E^∘] ≥ P[window]·(1 − ½)`, and (ε_j/ε_{j−1})^{α²/2 + o_j(1)} absorbs `c/√T`, the
   constant offsets and the shift between T and logGap.
Any correct route is fine.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- A Fable worker writes `Internal/Sec6/Trace/`; do not touch it or existing Sec64 files (new files only); never `lake clean`.
- Use the full budget. Report per hard rule 10 (`#print axioms` for every new public theorem; base/KPZ theorems used).
