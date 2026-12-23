import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Tactic

/-! A real smooth transition with compact derivative and the scaled
band bounds needed near the zero set of the heat amplitude. -/
open Set Filter
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem smoothTransition_deriv_zero_left {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have H : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (show y < 0 from hy).le
  rw [H.deriv_eq]
  simp

theorem smoothTransition_deriv_zero_right {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have H : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (show 1 < y from hy).le
  rw [H.deriv_eq]
  simp

theorem smoothTransition_deriv_bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv Real.smoothTransition x| ≤ K := by
  have hC : Continuous (deriv Real.smoothTransition) :=
    (@Real.smoothTransition.contDiff 1).continuous_deriv le_rfl
  have hS : HasCompactSupport (deriv Real.smoothTransition) := by
    refine (isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra nh
    have hh : x < 0 ∨ 1 < x := by
      simp only [mem_Icc,not_and_or,not_le] at nh
      exact nh
    exact hx (hh.elim smoothTransition_deriv_zero_left smoothTransition_deriv_zero_right)
  obtain ⟨K,T⟩ := hS.exists_bound_of_continuous hC
  exact ⟨K,(norm_nonneg _).trans (T 0),fun x ↦ by simpa [Real.norm_eq_abs] using T x⟩

def sourceEntropyTransition (δ t : ℝ) : ℝ := Real.smoothTransition (t/δ-1)

theorem sourceEntropyTransition_smooth (δ : ℝ) : ContDiff ℝ ∞ (sourceEntropyTransition δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).sub contDiff_const)

theorem sourceEntropyTransition_zero {δ t : ℝ} (hδ : 0 < δ) (h : t ≤ δ) :
    sourceEntropyTransition δ t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith [(div_le_one hδ).2 h]

theorem sourceEntropyTransition_one {δ t : ℝ} (hδ : 0 < δ) (h : 2*δ ≤ t) :
    sourceEntropyTransition δ t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith [(le_div_iff₀ hδ).2 h]

theorem sourceEntropyTransition_deriv {δ : ℝ} (t : ℝ) :
    deriv (sourceEntropyTransition δ) t = deriv Real.smoothTransition (t/δ-1)/δ := by
  have h := ((@Real.smoothTransition.contDiff 1).differentiable le_rfl (t/δ-1)).hasDerivAt
  have p := ((hasDerivAt_id t).div_const δ).sub_const 1
  simpa only [sourceEntropyTransition,Function.comp_def,div_eq_mul_inv,one_mul] using (h.comp t p).deriv

theorem sourceEntropyTransition_deriv_bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ t,
      |deriv (sourceEntropyTransition δ) t| ≤ K/δ ∧
      (2*δ < t → deriv (sourceEntropyTransition δ) t = 0) := by
  obtain ⟨K,hK,H⟩ := smoothTransition_deriv_bounded
  refine ⟨K,hK,?_⟩
  intro δ hδ t
  rw [sourceEntropyTransition_deriv]
  constructor
  · rw [abs_div,abs_of_pos hδ]
    exact div_le_div_of_nonneg_right (H _) hδ.le
  · intro ht
    rw [smoothTransition_deriv_zero_right (by linarith [(lt_div_iff₀ hδ).2 ht] : 1 < t/δ-1),zero_div]

#print axioms sourceEntropyTransition_deriv_bounded
end
end WassersteinHarmonicMapUniqueness
