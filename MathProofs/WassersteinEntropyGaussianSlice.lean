import MathProofs.WassersteinGaussianUniformTails
import MathProofs.WassersteinGaussianLogScore

/-! Quantitative envelopes for the true heat density and entropy on positive
heat-time slices. The unsmoothed input need not have a density. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem integrable_heatNormSq_exp_quadratic {q : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Fin q → ℝ ↦ heatNormSq z * Real.exp (-c * heatNormSq z)) volume := by
  have hs : ∀ (z : Fin q → ℝ), Real.exp (-c * heatNormSq z) =
      ∏ i, Real.exp (-c * (z i)^2) := by
    intro z
    rw [← Real.exp_sum, heatNormSq, Finset.mul_sum]
  have hj (j : Fin q) : Integrable
      (fun z : Fin q → ℝ ↦ (z j)^2 * Real.exp (-c * heatNormSq z)) volume := by
    have h2 : Integrable (fun t : ℝ ↦ t^2 * Real.exp (-c*t^2)) volume := by
      refine (integrable_rpow_mul_exp_neg_mul_sq hc (show (-1:ℝ) < 2 by norm_num)).congr ?_
      exact Eventually.of_forall fun x ↦ by simp
    let g : Fin q → ℝ → ℝ := fun i t ↦ if i = j then t^2 * Real.exp (-c*t^2)
      else Real.exp (-c*t^2)
    have hg : ∀ i, Integrable (g i) volume := by
      intro i
      by_cases hij : i = j
      · simpa [g,hij] using h2
      · simpa [g,hij] using integrable_exp_neg_mul_sq hc
    have hx : Integrable (fun z : Fin q → ℝ ↦ ∏ i, g i (z i)) volume := by
      rw [volume_pi]
      exact Integrable.fintype_prod hg
    refine hx.congr (Eventually.of_forall fun z ↦ ?_)
    change (∏ i, g i (z i)) = (z j)^2 * Real.exp (-c * heatNormSq z)
    rw [hs z, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hprod : (∏ i ∈ Finset.univ.erase j, g i (z i)) =
        ∏ i ∈ Finset.univ.erase j, Real.exp (-c*(z i)^2) := by
      exact Finset.prod_congr rfl fun i hi ↦ if_neg (Finset.ne_of_mem_erase hi)
    rw [hprod]
    simp [g,mul_assoc]
  simp only [heatNormSq,Finset.sum_mul]
  exact integrable_finset_sum _ fun j _ ↦ hj j

theorem integrable_exp_heatNormSq {q : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Fin q → ℝ ↦ Real.exp (-c * heatNormSq z)) volume := by
  simp only [heatNormSq,Finset.mul_sum,Real.exp_sum]
  rw [volume_pi]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hc

theorem gaussian_heat_slice_entropy_envelope {q : ℕ} {a b R : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R) :
    ∃ E : (Fin q → ℝ) → ℝ, Integrable E volume ∧
      ∀ (s : ℝ≥0), a ≤ (s : ℝ) → (s : ℝ) ≤ b →
      ∀ (μ : Measure (Fin q → ℝ)), ∀ [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, heatNormSq y ≤ R) →
      ∀ z, let ρ := ∫ y, gaussianHeatDensity s (y,z) ∂μ
        |ρ * Real.log ρ| ≤ E z := by
  have hb : 0 < b := ha.trans_le hab
  let A := |Real.log (heatNormalizingConstant q b)| +
    |Real.log (heatNormalizingConstant q a)| + R/(2*a) + R/(4*b)
  let C := heatNormalizingConstant q a * Real.exp (R/(4*b))
  let c := 1/(8*b)
  let E (z : Fin q → ℝ) := (A + heatNormSq z/(2*a)) * (C * Real.exp (-c * heatNormSq z))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C,heatNormalizingConstant]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨E, ?_, ?_⟩
  · refine (((integrable_exp_heatNormSq (q := q) hc).const_mul (A*C)).add
        ((integrable_heatNormSq_exp_quadratic (q := q) hc).const_mul (C/(2*a)))).congr ?_
    exact Eventually.of_forall fun z ↦ by dsimp [E]; ring
  intro s hs₁ hs₂ μ _ hu z ρ
  obtain ⟨hp,hl,hh⟩ := gaussian_heat_uniform_log_bounds ha hs₁ hs₂ μ hu z
  have hZ : 0 ≤ heatNormSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpoly : 0 ≤ A + heatNormSq z/(2*a) := by positivity
  have hlog : |Real.log ρ| ≤ A + heatNormSq z/(2*a) := by
    have ll := le_abs_self (Real.log (heatNormalizingConstant q a))
    have lr := neg_abs_le (Real.log (heatNormalizingConstant q b))
    have p : 0 ≤ R/(2*a) := by positivity
    have t : 0 ≤ R/(4*b) := by positivity
    have u : 0 ≤ (heatNormSq z/2)/(4*b) := by positivity
    have f : (heatNormSq z/2-R)/(4*b) = (heatNormSq z/2)/(4*b)-R/(4*b) := by ring
    have e : (2*(heatNormSq z+R))/(4*a) = heatNormSq z/(2*a)+R/(2*a) := by ring
    rw [f] at hh
    rw [e] at hl
    apply abs_le.mpr
    dsimp [A]
    constructor <;> linarith [abs_nonneg (Real.log (heatNormalizingConstant q a)),
      abs_nonneg (Real.log (heatNormalizingConstant q b)),
      show 0 ≤ heatNormSq z/(2*a) by positivity]
  have hρ : ρ ≤ C * Real.exp (-c * heatNormSq z) := by
    have H := (gaussian_heat_uniform_tail_mixture ha hs₁ hs₂ μ hu z).2
    have e : -(heatNormSq z/2-R)/(4*b) = R/(4*b)+(-c * heatNormSq z) := by
      dsimp [c]; ring
    rw [e, Real.exp_add,← mul_assoc] at H
    exact H
  rw [abs_mul,abs_of_pos hp]
  exact (mul_le_mul hρ hlog (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)).trans
    (by dsimp only [E]; rw [mul_comm])
#print axioms gaussian_heat_slice_entropy_envelope
end
end WassersteinHarmonicMapUniqueness
