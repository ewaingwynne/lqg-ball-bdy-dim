# F1 design note: trace-determined condition 7, Markov identification, Lemma 4.4

Files: `LQGBallBdyDim/Internal/Sec6/Trace/`. Unit scale: `V = B_{1/3}(0)`, `ρ = 1/3`, `h` normalized whole-plane GFF.

## Key decision: keep G3's sandwich, push it forward to a trace space, pull back by sufficiency
* Trace space `Y := ℕ × Bool → ℝ` (countable product). Inner trace `traceIn : DistOn B_{1/3} → Y`:
  `traceIn x (k, b) = lim_m lim_n x(τ_{k,b,m,n})`, `τ` = mollified circle-mode test function at radius
  `r_m ↑ 1/3` (index `k = 0`: circle average), cut to `TestOn B_{1/3}`. Measurable, and a function of the field on
  every inner collar by construction.
* Reconstruction `traceHarm : Y → DistOn B_{1/3}` (`φ ↦ ∫ (y_0 + Σ_k (|u|/ρ)^k (...)) φ`), measurable.
* Deterministic: if `x` is (the distribution of) a harmonic function on `B_{1/3}` then the trace limits exist and
  `traceHarm (traceIn x) = x` (Fourier series of a harmonic function on a disc; modes at radius `r` are `r^k c_k`).
* **Sufficiency (abstract, no kernels)**: `α, α'` independent of `ζ`; `Ψ(τ α) = α`, `Ψ(τ α') = α'`,
  `τ(α+ζ) = τ α`, `τ(α'+ζ) = τ α'` a.s.; `law(τ α).withDensity m = law(τ α')`  ⟹
  `law(α+ζ).withDensity (m ∘ τ) = law(α'+ζ)`. Applied with `ζ = h̊_{1/3}|_B` (Markov on `B_{1/3}`),
  `α = 𝔥_{1/3}|_B`, `α' = (𝔥_{1/3} − 𝔥_𝔻 + f)|_B` (both measurable w.r.t. the field outside `B_{1/3}`), so that
  `α + ζ = h|_B` and `α' + ζ = (h̊_𝔻 + f)|_B`. This is Lemma 4.4: the RN derivative is `m ∘ traceIn`.
* Sandwich: `RN.lemma_6_5_abstract` with `W := Y`, `R := traceIn ∘ distRes`, base `= law(traceIn(h|_B))`
  (mutual a.c. = `plane_mutually_ac` pushed forward). Output `lo, hi, m_f` on `Y`; then
  `Mv f := m_f ∘ traceIn`, `cond7T := traceIn ⁻¹' goodSet lo hi L = cond7 (lo ∘ traceIn) (hi ∘ traceIn) L`.
  The landed `comparison_4_17` applies verbatim (it takes the versions and bounds as hypotheses), and
  `cond7T` is a `Set (DistOn B_{1/3})`, so it plugs into `cond7Ev` unchanged.

## Markov identification (deliverable 1), covariance route (no zero-boundary covariance, no "no mass on circle")
For `r < ρ`: `mode_k(h, r) = A_r + B_r`, `A_r = r^k c_k(𝔥)` (outside-measurable), `B_r` = mode of `h̊` (independent of
the outside, centered). With `N = mode_k(h, ρ)` (a.e. outside-measurable by GT1 closed-annulus locality):
`cov(A_r, N) = cov(mode(h,r), N) = (r/ρ)^k/(4k)`, `Var A_r ≤ Var mode(h,r) = 1/(4k)`, hence
`Var(ρ^k c_k − N) ≤ ((ρ/r)^{2k} − 1)/(4k) → 0`: `ρ^k c_k(𝔥) = mode_k(h, ρ)` a.s. `k = 0` likewise with circle averages.
Then a.s. `traceIn(h|_B) = traceIn(𝔥|_B) =` modes of `h` on `∂B_{1/3}` (GT1 continuity in `r`), which gives (iv):
`{h|_B ∈ cond7T}` is a.s. equal to an event of `σ(modes of h on ∂B_{1/3})`, a.e. measurable w.r.t. the field on any
outer collar; inner-collar measurability is exact.

## Order of work
Sufficiency → HarmSeries → TraceMap → MarkovModes → Cond7T (Lemma 6.4 trace form, (4.17), locality, transport).

## Final status (2026-12-10)

Implemented in `LQGBallBdyDim/Internal/Sec6/Trace/` (11 files, 2064 lines, no placeholders, each module builds):
`Sufficiency`, `HarmSeries`, `TraceMap`, `TraceHarm`, `IndepDecomp`, `ModeFacts`, `MarkovModes`, `HarmBallIdent`,
`Lemma44`, `Cond7T`, `Cond7TLocal`.

- Deliverable 1: `Trace.ae_harm_eq_harmBall` (centre 0, any ρ > 0): a.s. the harmonic part is represented on
  `B_ρ(0)` by `u ↦ circleAvg h ρ 0 + harmBall h 0 ρ u`; also `Trace.ae_traceHarm_bdy`, `Trace.ae_traceIn_harm_eq_bdy`.
- Deliverable 2: `Trace.cond7T`, `measurableSet_cond7T`, `lemma_6_4_trace`, `comparison_4_17_trace`,
  `aeEventIn_cond7T_annulus`.
- Deliverable 3: `Trace.lemma_4_4_trace`, `Trace.lemma_4_4`.
- Deliverable 4: `comparison_4_17_trace`, `lemma_6_4_trace`, `aeEventIn_cond7Ev_trace` (hypothesis `h7` of
  `lemma_4_3_of_cond7`).

Open: general centre `z` for deliverable 1; `lo, hi` are existential per `(P, h, H)` as in G3's `lemma_6_4`
(one fixed set across all `(z, j)` needs equality in law of the rescaled fields, a consumer obligation);
no separate scale-`(z, ε)` probability wrapper; only `s = 1/3`, `r = 1/2`.
