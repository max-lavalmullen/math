import MathProofs.WassersteinGaussianSourceTail

/-! An integrable Gaussian envelope for the actual differentiated entropy
density. The bound retains the original latent velocity only through its
coordinate L¹ norm, so it can be integrated against the joint phase law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_entropy_source_envelope {q : ℕ} {a b R T : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    ∃ P : HeatCoord q → ℝ, Integrable P volume ∧ (∀ z, 0 ≤ P z) ∧
      ∀ (s : ℝ≥0), a ≤ (s:ℝ) → (s:ℝ) ≤ b →
      ∀ (μ : Measure (HeatCoord q)), ∀ [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, heatNormSq y ≤ R) →
      ∀ (z y u : HeatCoord q) (c : ℝ), heatNormSq y ≤ R → |c| ≤ T →
      let ρ := ∫ w, gaussianHeatDensity s (w,z) ∂μ
      |(1+Real.log ρ)*gaussianRealHeatKernel s y z *
        (c*gaussianKernelTimeFactor s y z+gaussianKernelLatentFactor s y z u)| ≤
        P z*(1+∑ j,|u j|) := by
  let A := 1+|Real.log (heatNormalizingConstant q a)|+
    |Real.log (heatNormalizingConstant q b)|+R/(2*a)+R/(4*b)+1/(2*a)
  let B := T*((q:ℝ)/(2*a)+(1+R)/(2*a^2)) +(2+R)/(2*a)
  let C := heatNormalizingConstant q a*Real.exp (R/(4*b))
  let d := 1/(8*b)
  have hb := ha.trans_le hab
  have a₀ : 0 ≤ A := by dsimp [A]; positivity
  have b₀ : 0 ≤ B := by dsimp [B]; positivity
  have c₀ : 0 ≤ C := by dsimp [C,heatNormalizingConstant]; positivity
  have d₀ : 0 < d := by dsimp [d]; positivity
  let P (z : HeatCoord q) := (A*B*C)*((1+heatNormSq z)^2*Real.exp (-d*heatNormSq z))
  have W (z : HeatCoord q) : 0 ≤ heatNormSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨P,(gaussian_polynomial_integrable d₀ 2).const_mul _, fun z ↦ by dsimp [P]; positivity,?_⟩
  intro s hs₁ hs₂ μ _ hu z y u c hy hc ρ
  let S := heatNormSq z
  let V := ∑ j, |u j|
  have s₀ : 0 ≤ S := W z
  have v₀ : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨hp,L,H⟩ := gaussian_heat_uniform_log_bounds ha hs₁ hs₂ μ hu z
  change Real.log (heatNormalizingConstant q b)-(2*(S+R))/(4*a) ≤ Real.log ρ at L
  change Real.log ρ ≤ Real.log (heatNormalizingConstant q a)-(S/2-R)/(4*b) at H
  have lB : |1+Real.log ρ| ≤ A*(1+S) := by
    have l₁ : (2*(S+R))/(4*a) = S/(2*a)+R/(2*a) := by ring
    have l₂ : (S/2-R)/(4*b) = S/(8*b)-R/(4*b) := by ring
    rw [l₁] at L
    rw [l₂] at H
    have pS : 0 ≤ S/(8*b) := by positivity
    have pR : 0 ≤ R/(2*a) := by positivity
    have pR' : 0 ≤ R/(4*b) := by positivity
    have pa : 0 ≤ 1/(2*a) := by positivity
    have aL : 1/(2*a) ≤ A := by dsimp [A]; linarith [abs_nonneg (Real.log (heatNormalizingConstant q a)),abs_nonneg (Real.log (heatNormalizingConstant q b))]
    have mS : S/(2*a) ≤ A*S := by rw [div_eq_mul_inv]; simpa only [one_div,mul_comm] using mul_le_mul_of_nonneg_right aL s₀
    have AL : -A ≤ 1+Real.log (heatNormalizingConstant q b)-R/(2*a) := by
      dsimp [A]
      linarith [neg_abs_le (Real.log (heatNormalizingConstant q b)),
        abs_nonneg (Real.log (heatNormalizingConstant q a))]
    have AH : 1+Real.log (heatNormalizingConstant q a)+R/(4*b) ≤ A := by
      dsimp [A]
      linarith [le_abs_self (Real.log (heatNormalizingConstant q a)),
        abs_nonneg (Real.log (heatNormalizingConstant q b))]
    apply abs_le.mpr
    rw [mul_add,mul_one]
    constructor <;> linarith [mul_nonneg a₀ s₀]
  have J := gaussian_source_coefficient_polynomial ha hs₁ hR hT hc y z u hy
  change |c*gaussianKernelTimeFactor s y z+gaussianKernelLatentFactor s y z u| ≤
    (T*((q:ℝ)/(2*a)+(1+R)/(2*a^2)) + ((2+R)/(2*a))*V)*(1+S) at J
  have jB : |c*gaussianKernelTimeFactor s y z+gaussianKernelLatentFactor s y z u| ≤
      B*(1+V)*(1+S) := by
    refine J.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have C₁ : 0 ≤ T*((q:ℝ)/(2*a)+(1+R)/(2*a^2)) := by positivity
    have C₂ : 0 ≤ (2+R)/(2*a) := by positivity
    change _ ≤ (T*((q:ℝ)/(2*a)+(1+R)/(2*a^2))+(2+R)/(2*a))*(1+V)
    nlinarith [mul_nonneg C₁ v₀]
  have gP : 0 ≤ gaussianRealHeatKernel s y z := by unfold gaussianRealHeatKernel heatNormalizingConstant; positivity
  have gB : gaussianRealHeatKernel s y z ≤ C*Real.exp (-d*S) := by
    have h := (gaussian_heat_uniform_tail_pointwise ha hs₁ hs₂ y z hy).2
    have e : -(heatNormSq z/2-R)/(4*b) = R/(4*b)+(-d*S) := by dsimp [d,S]; ring
    rw [e,Real.exp_add,← mul_assoc] at h
    rwa [gaussianRealHeatKernel_agrees]
  rw [abs_mul,abs_mul,abs_of_nonneg gP]
  refine (mul_le_mul (mul_le_mul lB gB gP (by positivity)) jB (abs_nonneg _) (by positivity)).trans ?_
  change (A*(1+S))*(C*Real.exp (-d*S))*(B*(1+V)*(1+S)) ≤
    ((A*B*C)*((1+S)^2*Real.exp (-d*S)))*(1+V)
  exact le_of_eq (by ring)

#print axioms gaussian_entropy_source_envelope
end
end WassersteinHarmonicMapUniqueness
