# Packet GM1: construct `GaussMajorant A` (the Gaussian majorant for Lemmas 6.4/6.5)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Context: packet G3 (commit 6f5b6c6) landed Lemmas 6.4/6.5, condition 7 and the comparison (4.17) **modulo** the structure
`GaussMajorant A` in `LQGBallBdyDim/Internal/Sec6/RN/Lemma65.lean`. Read that file, `RN/PlaneAC.lean` (`harmCut`, `psi13`,
`shiftSub`, `exists_shift_of_harmonic`), `review/plans/G3-cond7-design.md`, and paper §6.3 (`source/paper.txt` L3244–L3377,
the proof of Lemma 6.5) and audit notes S4-04, S4-G8 (`review/source-audit/S4.md`).

## Target
A new file (or files) `LQGBallBdyDim/Internal/Sec6/RN/Majorant*.lean` proving
`theorem gaussMajorant_nonempty (A : ℝ) (hA : 0 ≤ A) : Nonempty (GaussMajorant A)` (drop `hA` if not needed), with the
structure exactly as landed (do not edit `Lemma65.lean`'s structure; if a field is unprovable as stated, stop and report why),
and then the unconditional corollaries `lemma_6_5`, `lemma_6_4`, and the unconditional (4.17) comparison
(`comparison_4_17` instantiated) in a new file `RN/Final.lean`.

## Plan (from the G3 worker; correct it if you find a shorter route)
1. f ∈ harmClass A ⇒ f = Re F₀ on a disc, F₀ analytic, F₀(0) = 0 (Mathlib: `HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`
   or similar). Coefficient bound `|c_n| ≤ C·A·ρ₁⁻ⁿ` for a fixed ρ₁ < 1/2 (Borel–Carathéodory `Complex.borelCaratheodory_zero`
   + Cauchy `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` / `iteratedDeriv` bounds; or directly the Fourier coefficients
   of f on the circle of radius ρ₁: `|a_n|, |b_n| ≤ 2A ρ₁⁻ⁿ`).
2. κ(x) := Σ_{n≥1} C A ρ₁⁻ⁿ (|x(L Re zⁿ)| + |x(L Im zⁿ)|) where `L g = cmTestOn(shiftSub-type cut of g)`; choose ψ's support
   radius ρ₀ < ρ₁ so the weights are summable against the growth of `x(L zⁿ)`: for each x, `|x(L zⁿ)| ≤ C_x · ‖L zⁿ‖_{K,k}`
   (continuity of x on 𝓓_K, K = supp ψ; `DistOn U` is Mathlib's `𝓓'(U, ℝ)`), and `‖L zⁿ‖_{K,k} ≲ n^{k+1} ρ₀^{n−k−1}`.
   If κ(x) = ∞ is possible for some x, define κ via `tsum` with an explicit summability proof or take κ := 0 off a null set
   only if the structure allows (it does not: `bound` is for all x — so prove summability for every x).
3. `bound` for all f simultaneously: x(L f) = Σ_n (…)·x(L Re zⁿ) + (…)·x(L Im zⁿ), from seminorm convergence of the partial
   sums `L(f − f_N) → 0` in 𝓓_K (Lemma 6.6, `Internal/Sec6/Lemma66.lean`, or explicit derivative bounds of the power series
   tail on B_{ρ₀}) and continuity of x. No completeness of 𝓓_K is needed (the limit `L f` exists a priori).
4. `energy`: Dirichlet energy of ψf bounded uniformly over harmClass A (sup bounds on f and ∇f on supp ψ via Lemma 6.6).
5. `integrable`: Var x(L Re zⁿ) = Dirichlet energy of ψ Re zⁿ ≲ n² ρ₀^{2n} (the zero-boundary GFF covariance —
   find the base lemma, e.g. `covNorm_cmSigma`, `IsZeroBoundaryGFF` API), Gaussian mgf `E e^{t|G|} ≤ 2e^{t²σ²/2}`, and
   Hölder/Jensen with geometric weights: `E exp(Σ w_n Y_n) ≤ Π (E exp(w_n Y_n/θ_n))^{θ_n}`-type, or `exp(Σ θ_n a_n) ≤ Σ θ_n
   exp(a_n)` with Σθ_n = 1 (convexity) — this last one gives a simple proof.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker (Thm 2.9, `Internal/Sec2/Thm29/`) builds in the same project; do not touch `Internal/Sec2/`; never
  `lake clean`. New files only (do not edit landed files; report if unavoidable).
- Use the full budget; do not stop after one helper. Land steps in order, each file compiling. If the full target cannot be
  closed, land the proved fields as separate lemmas and report the exact Lean statement of what remains.
- Report per hard rule 10: files, approach, commands and output, `#print axioms` for each new public theorem, base theorems
  used (hard rule 13).
