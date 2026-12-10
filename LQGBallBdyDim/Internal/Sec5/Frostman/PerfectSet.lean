import Mathlib

/-!
# Frostman glue (packet D1): the set of perfect points `𝒫` of (5.44)

For lattices `Z n ⊆ ℂ` and events `G n z`, put `Z'_n(ω) = {z ∈ Z n | ω ∈ G n z}` (the paper's `Z'_n`).
We use the characterisation stated after (5.44) as the definition (this is what Lemma 5.18 uses):

`perfectSet Z G ω = {u | ∃ n_j → ∞, z_j ∈ Z'_{n_j}(ω), z_j → u} = ⋂_N closure (⋃_{n ≥ N} Z'_n(ω))`.

`perfectSet_eq_seq` proves the equality of the two descriptions.  The union of balls
`⋂_N ⋃_{n ≥ N} ⋃_{z ∈ Z'_n} B_{ε_{n-3}}(z)` printed in (5.44) is contained in it when `ε_{n-3} → 0`
(`limsup_ball_subset_perfectSet`); the converse inclusion fails in general, and only the sequence description
is used in the paper (Lemma 5.18, last step of Prop 5.19).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace LQGBallBdyDim

variable {Ω : Type*}

/-- `Z'_n(ω) = {z ∈ Z n | ω ∈ G n z}` -/
def goodPts (Z : ℕ → Finset ℂ) (G : ℕ → ℂ → Set Ω) (n : ℕ) (ω : Ω) : Set ℂ :=
  {z | z ∈ Z n ∧ ω ∈ G n z}

/-- the set of perfect points (5.44), as `⋂_N closure (⋃_{n ≥ N} Z'_n)` -/
def perfectSet (Z : ℕ → Finset ℂ) (G : ℕ → ℂ → Set Ω) (ω : Ω) : Set ℂ :=
  ⋂ N : ℕ, closure (⋃ n ∈ Ici N, goodPts Z G n ω)

lemma isClosed_perfectSet (Z : ℕ → Finset ℂ) (G : ℕ → ℂ → Set Ω) (ω : Ω) :
    IsClosed (perfectSet Z G ω) :=
  isClosed_iInter fun _ => isClosed_closure

/-- the description by sequences: `n_j → ∞`, `z_j ∈ Z'_{n_j}`, `z_j → u` -/
theorem perfectSet_eq_seq (Z : ℕ → Finset ℂ) (G : ℕ → ℂ → Set Ω) (ω : Ω) :
    perfectSet Z G ω = {u | ∃ (n : ℕ → ℕ) (z : ℕ → ℂ), StrictMono n ∧
      (∀ j, z j ∈ goodPts Z G (n j) ω) ∧ Tendsto z atTop (𝓝 u)} := by
  ext u
  simp only [perfectSet, mem_iInter, mem_ofPred_eq]
  constructor
  · intro hu
    -- build the sequence recursively
    have key : ∀ (N : ℕ) (j : ℕ), ∃ n ≥ N, ∃ z ∈ goodPts Z G n ω, dist z u < 1 / ((j : ℝ) + 1) := by
      intro N j
      have := (Metric.mem_closure_iff.1 (hu N)) (1 / ((j : ℝ) + 1)) (by positivity)
      obtain ⟨v, hv, hd⟩ := this
      simp only [mem_iUnion, mem_Ici] at hv
      obtain ⟨n, hn, hvz⟩ := hv
      exact ⟨n, hn, v, hvz, by rwa [dist_comm]⟩
    choose f hf z hz hd using key
    -- n j := f (n (j-1) + 1) j
    let nseq : ℕ → ℕ := fun j => Nat.rec (f 0 0) (fun k nk => f (nk + 1) (k + 1)) j
    have hnseq_succ : ∀ k, nseq (k + 1) = f (nseq k + 1) (k + 1) := fun k => rfl
    have hmono : StrictMono nseq := strictMono_nat_of_lt_succ fun k => by
      rw [hnseq_succ]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hf _ _)
    refine ⟨nseq, fun j => Nat.recOn j (z 0 0) fun k _ => z (nseq k + 1) (k + 1), hmono, ?_, ?_⟩
    · intro j
      cases j with
      | zero => exact hz 0 0
      | succ k => exact hz _ _
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
      refine ⟨J, fun j hj => ?_⟩
      cases j with
      | zero =>
        have : J = 0 := Nat.le_zero.1 hj
        subst this
        exact (hd 0 0).trans hJ
      | succ k =>
        refine (hd _ _).trans (lt_of_le_of_lt ?_ hJ)
        apply one_div_le_one_div_of_le (by positivity)
        have : (J : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hj
        linarith
  · rintro ⟨n, z, hn, hz, hlim⟩ N
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    simp only [mem_iUnion, mem_Ici]
    exact ⟨n j, hj.trans (hn.id_le j), hz j⟩

/-- the union of balls printed in (5.44) is contained in the set of perfect points when the radii tend to
zero -/
theorem limsup_ball_subset_perfectSet (Z : ℕ → Finset ℂ) (G : ℕ → ℂ → Set Ω) (ω : Ω) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) :
    (⋂ N : ℕ, ⋃ n ∈ Ici N, ⋃ z ∈ goodPts Z G n ω, ball z (r n)) ⊆ perfectSet Z G ω := by
  intro u hu
  refine mem_iInter.2 fun N => ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hev : ∀ᶠ n in atTop, r n < ε := hr.eventually (gt_mem_nhds hε)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  have := mem_iInter.1 hu (max N M)
  simp only [mem_iUnion, mem_Ici] at this
  obtain ⟨n, hn, z, hz, huz⟩ := this
  refine ⟨z, mem_iUnion₂.2 ⟨n, (le_max_left _ _).trans hn, hz⟩, ?_⟩
  rw [mem_ball] at huz
  linarith [hM n ((le_max_right _ _).trans hn)]

end LQGBallBdyDim
