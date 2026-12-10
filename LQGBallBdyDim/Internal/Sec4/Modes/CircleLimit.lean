import LQGBallBdyDim.Internal.Sec4.HarmPart
import LQGBallBdyDim.Infrastructure.GFF.CircleModes.ModeLimit

/-!
# Almost sure limits and covariances of the circle modes of a whole-plane GFF

Gwynne, arXiv:1909.08588, §4.1 (S2-G1, S2-G2).  For `k ≥ 1` and `r > 0`, the mollified pairings
`circlePairN (h ω) z r w n` with `w = cos kθ`, `sin kθ` converge almost surely along the full sequence
(`ae_tendsto_circlePairN`), so that `circlePair` (a `limUnder`) is the a.s. limit; the limits are jointly
Gaussian with covariance
`Cov(⟨h, w⟩_{z,r}, ⟨h, w'⟩_{z,r'}) = (min r r' / max r r')^k / (4k)` if `w = w'` and `0` otherwise
(`cov_circlePair_modes`), with the normalisation of `circlePair` (`(2π)⁻¹ ∫`); for `cmode`, `smode`
(a factor `2`) this is `(min r r' / max r r')^k / k`, `1/k` for `r = r'` (`cov_cmode`, `var_cmode`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric LQGMetric

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem circlePairN_modeW (f : DistC) (b : Bool) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) (r : ℝ) (n : ℕ) :
    circlePairN f z r (modeW b k) n = f (circWm b k n z r) := by
  rw [circWm_of_le b hk, apply_circW (continuous_modeW b k)]
  rfl

theorem circlePairN_modeW_fun (f : DistC) (b : Bool) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) (r : ℝ) :
    circlePairN f z r (modeW b k) = fun n => f (circWm b k n z r) :=
  funext (circlePairN_modeW f b hk z r)

theorem ae_tendsto_circlePairN (hh : IsWholePlaneGFF h P) (b : Bool) {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : 0 < r) (z : ℂ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => circlePairN (h ω) z r (modeW b k) n) atTop
      (𝓝 (circlePair (h ω) z r (modeW b k))) := by
  filter_upwards [ae_exists_tendsto_circWm hh b hk hr z] with ω ⟨a, ha⟩
  have : Tendsto (circlePairN (h ω) z r (modeW b k)) atTop (𝓝 a) := by
    rw [circlePairN_modeW_fun _ b hk]; exact ha
  rw [circlePair, this.limUnder_eq]
  exact this

theorem measurable_circlePair_mode (hh : IsWholePlaneGFF h P) (b : Bool) (k : ℕ) (z : ℂ) (r : ℝ) :
    Measurable fun ω => circlePair (h ω) z r (modeW b k) :=
  (measurable_circlePair z r (continuous_modeW b k)).comp hh.measurable

/-- joint Gaussian law and covariance of two circle modes (any centres) -/
theorem cov_circlePair_modes (hh : IsWholePlaneGFF h P) (b : Bool) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) {r : ℝ}
    (hr : 0 < r) (b' : Bool) {k' : ℕ} (hk' : 1 ≤ k') (z' : ℂ) {r' : ℝ} (hr' : 0 < r') :
    cov[fun ω => circlePair (h ω) z r (modeW b k), fun ω => circlePair (h ω) z' r' (modeW b' k'); P] =
      modeCovConst b k z r b' k' z' r' ∧
    Var[fun ω => circlePair (h ω) z r (modeW b k); P] = modeCovConst b k z r b k z r ∧
    P.map (fun ω => circlePair (h ω) z r (modeW b k)) =
      gaussianReal 0 (modeCovConst b k z r b k z r).toNNReal := by
  have := modes_gaussian_cov hh (measurable_circlePair_mode hh b k z r)
    (measurable_circlePair_mode hh b' k' z' r') b hk z hr b' hk' z' hr'
    (by simpa only [circlePairN_modeW_fun _ b hk] using ae_tendsto_circlePairN hh b hk hr z)
    (by simpa only [circlePairN_modeW_fun _ b' hk'] using ae_tendsto_circlePairN hh b' hk' hr' z')
  exact ⟨this.2.2.2.2.2.2, this.2.2.2.2.1, this.1⟩

/-- covariance of circle modes with a common centre: `s^k/(4k)` for equal modes, `0` for different
cosine/sine or different `k` -/
theorem cov_circlePair_modes_same (hh : IsWholePlaneGFF h P) (b b' : Bool) {k k' : ℕ} (hk : 1 ≤ k)
    (hk' : 1 ≤ k') (z : ℂ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    cov[fun ω => circlePair (h ω) z r (modeW b k), fun ω => circlePair (h ω) z r' (modeW b' k'); P] =
      if b = b' ∧ k = k' then (min r r' / max r r') ^ k / (4 * k) else 0 := by
  rw [(cov_circlePair_modes hh b hk z hr b' hk' z hr').1, modeCovConst_same b b' hk hk' z hr hr']

theorem circlePair_cos_eq (f : DistC) (z : ℂ) (r : ℝ) (k : ℕ) :
    cmode f z r k = 2 * circlePair f z r (modeW true k) := by
  have : modeW true k = fun θ => Real.cos (k * θ) := funext fun θ => by simp
  rw [this]; rfl

theorem circlePair_sin_eq (f : DistC) (z : ℂ) (r : ℝ) (k : ℕ) :
    smode f z r k = 2 * circlePair f z r (modeW false k) := by
  have : modeW false k = fun θ => Real.sin (k * θ) := funext fun θ => by simp
  rw [this]; rfl

/-- covariance of the cosine modes `cmode` at radii `r, r'`: `(min/max)^k / k` -/
theorem cov_cmode (hh : IsWholePlaneGFF h P) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') :
    cov[fun ω => cmode (h ω) z r k, fun ω => cmode (h ω) z r' k; P] = (min r r' / max r r') ^ k / k := by
  simp only [circlePair_cos_eq]
  rw [covariance_const_mul_left, covariance_const_mul_right,
    cov_circlePair_modes_same hh true true hk hk z hr hr']
  have : (k : ℝ) ≠ 0 := by positivity
  simp only [and_self, ite_true]
  field_simp; norm_num

theorem var_cmode (hh : IsWholePlaneGFF h P) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Var[fun ω => cmode (h ω) z r k; P] = 1 / k := by
  have hm : Measurable fun ω => cmode (h ω) z r k := (measurable_cmode z r k).comp hh.measurable
  rw [← covariance_self hm.aemeasurable, cov_cmode hh hk z hr hr]
  simp [div_self hr.ne']

end LQGBallBdyDim
