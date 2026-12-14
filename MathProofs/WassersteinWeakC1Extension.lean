import MathProofs.WassersteinCompactC1Approx
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A distributional zero-flux functional with an integrable vector field
vanishes on compact C¹ tests if it vanishes on compact C∞ tests. -/
open ContinuousLinearMap Function Set MeasureTheory Filter
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem compactC1_directional_integrable {ρ : Measure E} {W : E → E}
    (hW : Integrable W ρ) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z ↦ fderiv ℝ ψ z (W z)) ρ := by
  have hD := hψ.continuous_fderiv le_rfl
  obtain ⟨M,hM⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hD
  refine (hW.norm.const_mul M).mono' ?_ ?_
  · exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.comp_aestronglyMeasurable
      (hD.aestronglyMeasurable.prodMk hW.aestronglyMeasurable)
  · exact Eventually.of_forall fun z ↦ ((fderiv ℝ ψ z).le_opNorm (W z)).trans
      (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))

theorem weak_form_extends_to_compactC1 {ρ : Measure E} {W : E → E} (hW : Integrable W ρ)
    {U : Set E} (hU : IsOpen U)
    (H : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ z, fderiv ℝ ψ z (W z) ∂ρ) = 0)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hdom : tsupport ψ ⊆ U) :
    (∫ z, fderiv ℝ ψ z (W z) ∂ρ) = 0 := by
  let I := ∫ z, fderiv ℝ ψ z (W z) ∂ρ
  let K := ∫ z, ‖W z‖ ∂ρ
  have hK : 0 ≤ K := integral_nonneg fun _ ↦ norm_nonneg _
  by_contra hI
  change I ≠ 0 at hI
  let ε := |I| / (2*(K+1))
  have hε : 0 < ε := div_pos (abs_pos.mpr hI) (by positivity)
  obtain ⟨g,hg,hgc,hgu,_,hR⟩ := compactC1_smooth_approx hψ hc hU hdom hε
  have Hg := H g hg hgc hgu
  have hfI := compactC1_directional_integrable hW hψ hc
  have hgI := compactC1_directional_integrable hW (hg.of_le (by simp)) hgc
  have hi : Integrable (fun z ↦ fderiv ℝ ψ z (W z) - fderiv ℝ g z (W z)) ρ := hfI.sub hgI
  have R (z : E) : |fderiv ℝ ψ z (W z) - fderiv ℝ g z (W z)| ≤ ε * ‖W z‖ := by
    rw [abs_sub_comm, ← sub_apply, ← Real.norm_eq_abs]
    exact ((fderiv ℝ g z - fderiv ℝ ψ z).le_opNorm (W z)).trans
      (mul_le_mul_of_nonneg_right (hR z) (norm_nonneg _))
  have hiR : |I| ≤ ε*K := by
    have eq : (∫ z, fderiv ℝ ψ z (W z) - fderiv ℝ g z (W z) ∂ρ) = I := by
      rw [integral_sub hfI hgI, Hg, sub_zero]
    rw [← eq]
    calc
      _ ≤ ∫ z, |fderiv ℝ ψ z (W z) - fderiv ℝ g z (W z)| ∂ρ := abs_integral_le_integral_abs
      _ ≤ ∫ z, ε * ‖W z‖ ∂ρ := integral_mono hi.abs (hW.norm.const_mul ε) R
      _ = _ := integral_const_mul _ _
  have e : |I| = ε * (2*(K+1)) := (div_mul_cancel₀ _ (by positivity : 2*(K+1) ≠ 0)).symm
  rw [e] at hiR
  have j := (le_of_mul_le_mul_left hiR hε)
  linarith

#print axioms weak_form_extends_to_compactC1
end
end WassersteinHarmonicMapUniqueness
