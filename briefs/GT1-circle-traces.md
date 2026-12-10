# Packet GT1: circle-trace (Fourier-mode) infrastructure for the whole-plane GFF

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Why: conditions 7–9 of `E_{z,j}` and Lemma 4.4 need the harmonic part of the field in a disc, i.e. its trace on a circle, as an
a.s.-well-defined object that is determined by the field on any one-sided collar of the circle (audit S2-G2, S2-G4 in
`review/source-audit/S2.md`; §4 design `review/plans/S1-events-design.md`, its final status section). Packet S1 defined the
objects (`LQGBallBdyDim/Internal/Sec4/HarmPart.lean`: `circlePairN`, `circlePair` (a `limUnder`), `cmode`, `smode`, `modeSum`,
`harmBall`, `harmOut`, `harmIn`; `HarmExt.lean`: `harmOutExt`, `harmInExt`, `partOut`, `partIn`) but nothing proves the limits
exist. Read those files first, and the S1 worker's exact missing statement (quoted in the design note).

## Targets (new files under `LQGBallBdyDim/Infrastructure/GFF/CircleModes/` or `Internal/Sec4/Modes/`, ≤ 1500 lines each)
Let `g` be a whole-plane GFF (`IsWholePlaneGFF g P`; then also for `IsNormalizedWPGFF`), `z ∈ ℂ`, `k ≥ 1`, `w ∈ {cos kθ, sin kθ}`.
1. **Covariance and L² limit.** For r > 0, `circlePairN (g ω) z r w n` converges in L²(P) and a.s. along the full sequence or
   a subsequence (state which; if only along a subsequence, redefine nothing — prove `∀ᵐ ω, Tendsto (circlePairN …) atTop (𝓝 _)`
   using the bump-scale monotonicity used by the base circle-average theory, or report that only a subsequence works). Mode
   covariance: `Cov(X^k_r, X^k_{r'}) = (1/(2k))·(min r r' / max r r')^k` (normalisation as in `circlePair`, with the factor 2 in
   `cmode`), cosine and sine modes uncorrelated, modes of different k uncorrelated; modes k ≥ 1 do not see the normalisation
   constant. Route: expansion `−log|r e^{iθ} − r' e^{iθ'}| = −log max(r,r') + Σ_k (1/k)(r_</r_>)^k cos k(θ−θ')` (generalised
   Newton's theorem; `Infrastructure/GFF/RadialNewton.lean` is the k = 0 case) and the base covariance of pairings
   (look in `.lake/packages/lean-formalizations/LQGMetric/` for the GFF covariance kernel, the base circle-average files
   `CircleAvgAffine/Cov/Var/Limit/Kolm`, and `ae_tendsto_of_sq_incr_le`).
2. **Continuity in r.** A modification continuous in r ∈ (0, ∞) (Kolmogorov: base `CircleAvgKolm` or the KPZ continuity
   theorems), and that `circlePair (g ω) z r w` itself is a.s. continuous in r on compact r-intervals (or define the continuous
   version and show it agrees a.s. for each r).
3. **Locality.** For a < r < b (and for the one-sided cases r = a, r = b, through continuity from inside the annulus):
   `∃ F, Measurable[fieldSigma g (annulus z a b)] F ∧ (fun ω => circlePair (g ω) z r w) =ᵐ[P] F` — the S1 worker's
   `exists_measurable_circlePair_closed`, with `fieldSigma` as used in `Internal/Sec4/Lemma43*.lean`.
4. **Convergence of the mode series** (needed by `harmOutExt`/`harmInExt`/`harmBall`): a.s. the series converge locally
   uniformly on the open disc/annulus (mode growth `|X^k_r| ≤ C_ω·k` a.s., from Gaussian tails + Borel–Cantelli), so
   `harmBall`, `harmOut`, `harmIn` are harmonic there and `harmOutExt`/`harmInExt` agree with them (S1 lemmas
   `harmOutExt_apply_of_tendsto`).
5. **Identification with the Markov harmonic part** (stretch; do it if 1–4 land): for the decomposition of
   `Infrastructure/GFF/WholePlaneMarkov.lean` (`IsMarkovDecomp`, V = ball z ρ), the harmonic part equals `harmBall (g ω) z ρ`
   (minus circle-average normalisation as S1 defines it) on the ball a.s.: the zero-boundary part has vanishing modes at radius ρ.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker builds `Internal/Sec4/` lemma files (§4.3) in the same project: do not edit existing Sec4 files (new files
  only; if a Sec4 definition must change, stop and report); never `lake clean`.
- Use the full budget; land 1 → 5 in order, each file compiling. Report per hard rule 10 (`#print axioms` for each new public
  theorem; base/KPZ theorems used, hard rule 13) and the exact statements of anything left open.
