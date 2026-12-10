import LQGBallBdyDim.Internal.Sec4.Scales

/-!
# §4.1: harmonic parts `𝔥_{z,j}`, `𝔥^{out}_{z,j}`, `𝔥^{in}_{z,j}` as measurable functionals of the field

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1272-L1290) and (4.5).

The harmonic functions of the paper are defined from boundary traces of the field on circles.  Here
they are explicit measurable functionals of `f : DistC` (S2-Q1, S2-G1, S2-G2):

* `circlePair f z r g = (2π)⁻¹ ∫ g(θ) f(z + r e^{iθ}) dθ` (limit of the mollified pairings, exactly as the
  base `circleAvg`, which is the case `g = 1`); `cmode`, `smode` are the cosine/sine modes (`g = cos kθ`,
  `sin kθ`); junk value `0` if the limit does not exist (the limit exists a.s., as for `circleAvg`);
* `modeSum` : the Fourier series `Σ_k w_k (C_k cos kφ + S_k sin kφ)` as the limit of its partial sums
  (junk `0` if it does not converge; it converges absolutely a.s.);
* `harmBall f z r u` : value at `u ∈ B_r(z)` of the harmonic extension of `f|_{∂B_r(z)} - f_r(z)`;
* `harmOut f z a b u`, `harmIn f z a b u` : the harmonic functions on `A_{a,b}(z)` with boundary data
  `f - f_b(z)` on `∂B_b`, `0` on `∂B_a` (`out`), resp. `f - f_b(z)` on `∂B_a`, `0` on `∂B_b` (`in`); with the
  paper's `a = ε_j/3`, `b = ε_j`.  (For `in`, the data on `∂B_a` is `f - f_b(z)`, i.e. has mean
  `f_a(z) - f_b(z)`; `out` has mean zero on `∂B_b`.)

All three are measurable in `f` for fixed `(z, a, b, u)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal Topology

namespace LQGBallBdyDim

/-- the `n`-th mollified weighted circle pairing -/
def circlePairN (f : DistC) (z : ℂ) (r : ℝ) (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * f (bumpTest n (circleMap z r θ))

/-- `(2π)⁻¹ ∫_0^{2π} g(θ) f(z + r e^{iθ}) dθ` -/
def circlePair (f : DistC) (z : ℂ) (r : ℝ) (g : ℝ → ℝ) : ℝ :=
  limUnder atTop (circlePairN f z r g)

theorem circlePair_one (f : DistC) (z : ℂ) (r : ℝ) : circlePair f z r (fun _ => 1) = circleAvg f r z := by
  unfold circlePair circleAvg
  congr 1
  funext n
  simp [circlePairN, Real.circleAverage_def]

theorem measurable_circlePair (z : ℂ) (r : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable fun f : DistC => circlePair f z r g := by
  have hn : ∀ n : ℕ, StronglyMeasurable fun f : DistC => circlePairN f z r g n := by
    intro n
    have hm : Measurable fun q : DistC × ℝ => g q.2 * q.1 (bumpTest n (circleMap z r q.2)) :=
      (hg.measurable.comp measurable_snd).mul ((measurable_apply_bumpTest n).comp
        (measurable_fst.prodMk ((continuous_circleMap z r).measurable.comp measurable_snd)))
    have := (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 (2 * Real.pi)))).const_smul (2 * Real.pi)⁻¹
    convert this using 1
    funext f
    simp only [circlePairN, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rfl
  exact (StronglyMeasurable.limUnder (l := atTop) hn).measurable

/-- cosine mode `2 (2π)⁻¹ ∫ f cos kθ = π⁻¹ ∫ f cos kθ` -/
def cmode (f : DistC) (z : ℂ) (r : ℝ) (k : ℕ) : ℝ :=
  2 * circlePair f z r (fun θ => Real.cos (k * θ))

/-- sine mode -/
def smode (f : DistC) (z : ℂ) (r : ℝ) (k : ℕ) : ℝ :=
  2 * circlePair f z r (fun θ => Real.sin (k * θ))

theorem measurable_cmode (z : ℂ) (r : ℝ) (k : ℕ) : Measurable fun f : DistC => cmode f z r k :=
  (measurable_circlePair z r (by fun_prop)).const_mul _

theorem measurable_smode (z : ℂ) (r : ℝ) (k : ℕ) : Measurable fun f : DistC => smode f z r k :=
  (measurable_circlePair z r (by fun_prop)).const_mul _

/-- the Fourier series `Σ_{k} w_k (C_k cos kφ + S_k sin kφ)`, as the limit of partial sums -/
def modeSum (w : ℕ → ℝ) (φ : ℝ) (C S : ℕ → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ => ∑ k ∈ Finset.range N, w k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ))

theorem measurable_modeSum {X : Type*} [MeasurableSpace X] (w : ℕ → ℝ) (φ : ℝ) {C S : X → ℕ → ℝ}
    (hC : ∀ k, Measurable fun x => C x k) (hS : ∀ k, Measurable fun x => S x k) :
    Measurable fun x => modeSum w φ (C x) (S x) := by
  have hn : ∀ N : ℕ, StronglyMeasurable fun x => ∑ k ∈ Finset.range N,
      w k * (C x k * Real.cos (k * φ) + S x k * Real.sin (k * φ)) := fun N =>
    (Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (((hC k).mul_const _).add ((hS k).mul_const _))).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) hn).measurable

/-! ### The harmonic parts -/

/-- `𝔥_{z,j}(u)`: harmonic extension to `B_r(z)` of the trace of `f - f_r(z)` on `∂B_r(z)`, evaluated at `u`. -/
def harmBall (f : DistC) (z : ℂ) (r : ℝ) (u : ℂ) : ℝ :=
  modeSum (fun k => if k = 0 then 0 else (‖u - z‖ / r) ^ k) (Complex.arg (u - z))
    (fun k => cmode f z r k) (fun k => smode f z r k)

/-- coefficient of the `k`-th mode of the harmonic function in `A_{a,b}(z)` with data on `∂B_b` and `0` on `∂B_a` -/
def outW (a b ρ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((ρ / a) ^ k - (a / ρ) ^ k) / ((b / a) ^ k - (a / b) ^ k)

/-- coefficient with data on `∂B_a` and `0` on `∂B_b` -/
def inW (a b ρ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((b / ρ) ^ k - (ρ / b) ^ k) / ((b / a) ^ k - (a / b) ^ k)

/-- `𝔥^{out}`: harmonic on `A_{a,b}(z)` with boundary data `f - f_b(z)` on `∂B_b(z)` and `0` on `∂B_a(z)`. -/
def harmOut (f : DistC) (z : ℂ) (a b : ℝ) (u : ℂ) : ℝ :=
  modeSum (outW a b ‖u - z‖) (Complex.arg (u - z)) (fun k => cmode f z b k) (fun k => smode f z b k)

/-- `𝔥^{in}`: harmonic on `A_{a,b}(z)` with boundary data `f - f_b(z)` on `∂B_a(z)` and `0` on `∂B_b(z)`. -/
def harmIn (f : DistC) (z : ℂ) (a b : ℝ) (u : ℂ) : ℝ :=
  (circleAvg f a z - circleAvg f b z) * (Real.log (b / ‖u - z‖) / Real.log (b / a)) +
    modeSum (inW a b ‖u - z‖) (Complex.arg (u - z)) (fun k => cmode f z a k) (fun k => smode f z a k)

theorem measurable_harmBall (z : ℂ) (r : ℝ) (u : ℂ) : Measurable fun f : DistC => harmBall f z r u :=
  measurable_modeSum _ _ (fun k => measurable_cmode z r k) (fun k => measurable_smode z r k)

theorem measurable_harmOut (z : ℂ) (a b : ℝ) (u : ℂ) : Measurable fun f : DistC => harmOut f z a b u :=
  measurable_modeSum _ _ (fun k => measurable_cmode z b k) (fun k => measurable_smode z b k)

theorem measurable_harmIn (z : ℂ) (a b : ℝ) (u : ℂ) : Measurable fun f : DistC => harmIn f z a b u :=
  (((measurable_circleAvg_left a z).sub (measurable_circleAvg_left b z)).mul_const _).add
    (measurable_modeSum _ _ (fun k => measurable_cmode z a k) (fun k => measurable_smode z a k))

end LQGBallBdyDim
