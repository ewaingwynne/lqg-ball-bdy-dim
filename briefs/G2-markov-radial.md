# Packet G2: Lemma A.1 (Markov property), Lemma 6.6 (harmonic derivatives), Lemma 6.7 (radial/lateral independence)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588, Appendix A Lemma A.1 (`source/paper.txt` L3866–L3882), Lemma 6.6 (L3277–L3294),
Lemma 6.7 (L3387–L3420); TeX near L3195–L3203, L2858–L2870, L2900–L2930. Read `review/source-audit/S4.md` **S4-07, S4-09,
S4-G8, S4-G9, S4-G12, S4-G13** (and §6 "Cited inputs" rows for [GMS19], [DMS14], [DS11]); `review/source-audit/S2.md`
**S2-G6, S2-P3, S2-P7, S2-T11, S2-G12** (how §4/§6.4 use Markov and Lemma 6.7). Survey `review/M0-survey-base-api.md`
(§G3 circle averages, Markov `MarkovFinal.lmLem2_1`, `DFGPS.markov_normAt`, harmonic tools `MQ.norm_fderiv_le_of_harmonic`,
`CircleAvg.isPreBrownianReal_circleAvg`, `CircleAvgIndep.indepFun_circleAvg_restrict`, G3.2 "MISSING" radial/lateral).
Graph nodes: `lem:A.1`, `lem:6.6`, `lem:6.6#*`, `lem:6.7`, `lem:6.7#*` in `DEPGRAPH.md`, and their consumers (grep
`DEPGRAPH.md` for `lem:A.1`, `lem:6.7`, `lem:6.6`) — read the consumers to decide the exact generality needed.

Already landed (import; do not duplicate): `LQGBallBdyDim/Infrastructure/GFF/*` (Cameron–Martin, incl. the zero-boundary
version `ZeroBoundaryCM.lean`), `Internal/Foundations/*`. No frozen anchor is involved. New files under
`LQGBallBdyDim/Infrastructure/GFF/` (source-independent) or `LQGBallBdyDim/Internal/Sec6/`.

## Targets
1. **Lemma A.1 in the generality the paper uses.** For a normalized whole-plane GFF `h` (`IsNormalizedWPGFF`) and an open
   `V`: `h = h̊ + 𝔥` with `𝔥` harmonic on `V` and measurable w.r.t. (determined by) `h|_{ℂ∖V}`, `h̊` independent of
   `h|_{ℂ∖V}` with the law of a zero-boundary GFF on `V` (minus its ∂𝔻-average when `V ∩ ∂𝔻 ≠ ∅`). Survey: the base
   proves this for `V` disjoint from `∂𝔻` (`MarkovFinal.lmLem2_1`, `DFGPS.markov_normAt`). Determine from the consumers
   (Lemmas 4.4, 4.5, 4.11, 4.13, 5.10, `prop:4.8#E-z0`, 6.4, 6.10) which `V` occur — e.g. balls/annuli around `z` with
   `z ∈ B_{1/3}(0)` and radius ≤ 1/3, or the unit disc `𝔻` itself — and whether the `V ∩ ∂𝔻 ≠ ∅` case is needed at all.
   Land the base's form restated in project terms (σ-algebra of `h|_K` as the project/base defines it — find
   `Blueprint.fieldSigmaClosed` in `LQGMetric/Blueprint/M2Defs.lean`, used by the frozen Thm 2.9), plus whatever extension
   the consumers need; if the general case is needed and the base lacks it, state it exactly and report.
2. **Lemma 6.6** (S4-G8): derivative bounds for harmonic functions on `B_r(0)` by `sup_{B_r}|f|` on `B_s`, all orders
   (Cauchy estimate in 2-D, induction). Base `MQ.norm_fderiv_le_of_harmonic`, Mathlib `HarmonicOnNhd`.
3. **Lemma 6.7** (S4-G9, S4-09): for `h` normalized, the radial part `h_{|·|}(0)` (circle averages about 0) and the lateral
   part `h − h_{|·|}(0)` are independent; `t ↦ h_{e^{−t}}(0)` is a two-sided standard Brownian motion (one side:
   `CircleAvg.isPreBrownianReal_circleAvg`); and the restriction statements the paper needs (open sets, `b < 1`, S4-09).
   Route (S4-G9): jointly Gaussian with zero cross-covariance on a generating family of pairings ⇒ independence of the
   generated σ-algebras (path-level via continuous circle-average versions). [DMS14, Lemma 4.9] is not in the base;
   prove the covariance identity directly for the pairings you need (radial test functions vs. test functions with zero
   mean on every circle about 0) if that is shorter than a Hilbert-space orthogonality argument. Choose the form the
   consumers (`prop:4.8#apply-6.7`, `eq:6.23`, `lem:6.3*`, `lem:6.13*`) actually use and state it precisely.

## Process
- Compile with `lake env lean <file>`; build with `lake build <Module>`; `df -h ~` first; measure any heavy new import with
  `python3 -I tools/closure/clos.py <Module>`.
- Use the full budget; land 2 → 1 → 3 (each file compiling); do not stop after one helper. Lemma 6.7 is the large item:
  land its pieces with exact statements if it does not finish, and say precisely what remains.
- Report per hard rule 10: files changed, approach, exact commands and output, `#print axioms` for every new public
  theorem, the exact Lean statement of anything left unproved, the base theorems used (hard rule 13).
