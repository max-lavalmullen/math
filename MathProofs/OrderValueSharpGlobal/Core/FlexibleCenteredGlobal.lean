import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredConsequences
import MathProofs.OrderValueSharpGlobal.Core.Constant
import MathProofs.OrderValueDyadicScale
import MathProofs.OrderValueLimit
namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section
theorem ordered_mixed_sharp_policy_flexible {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (hab : mu X≤mu Y) (hbc : mu Y≤mu Z) (cover : FlexibleCoverBox unit) :
    (4/(4+exactK))*R3 X Y Z ≤ H3 X Y Z := by
  rcases eq_or_lt_of_le (mu_nonneg Z) with h | h
  · have R := r3_le_μsum X Y Z
    have H := h3_nonneg X Y Z
    have R0 : R3 X Y Z ≤ 0 := by linarith only [R,hab,hbc,h]
    have kp : 0 ≤ 4/(4+exactK) := div_nonneg (by norm_num) (by linarith [exactK_nonneg])
    exact (mul_nonpos_of_nonneg_of_nonpos kp R0).trans H
  · let s := (mu Z)⁻¹
    have hs : 0<s := inv_pos.mpr h
    have N : mu (scaleLaw s hs.le Z)=1 := by
      rw [mu_scale]
      exact inv_mul_cancel₀ h.ne'
    have U := normalized_sharp_of_mixed_cover_flexible (scaleLaw s hs.le X) (scaleLaw s hs.le Y)
      (scaleLaw s hs.le Z) (by simp only [mu_scale]; gcongr)
      (by simp only [mu_scale]; gcongr) N cover
    rw [r3_scale,h3_scale] at U
    apply le_of_mul_le_mul_left _ hs
    linarith only [U]

theorem all_mixed_sharp_policy_flexible {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k)
    (cover : FlexibleCoverBox unit) : (4/(4+exactK))*value (revealedThreeTree X Y Z) ≤
      value (hiddenThreeTree X Y Z) := by
  rw [revealedThree_value,hiddenThree_value]
  have swap₁ := (hr3_swap X Y Z).1
  have swap₂ := (hr3_swap X Y Z).2
  rcases le_total (mu X) (mu Y) with xy | yx
  · rcases le_total (mu Y) (mu Z) with yz | zy
    · exact ordered_mixed_sharp_policy_flexible X Y Z xy yz cover
    · rcases le_total (mu X) (mu Z) with xz | zx
      · rw [swap₂.1,swap₂.2]; exact ordered_mixed_sharp_policy_flexible X Z Y xz zy cover
      · rw [swap₂.1,swap₂.2, (hr3_swap X Z Y).1.1, (hr3_swap X Z Y).1.2]
        exact ordered_mixed_sharp_policy_flexible Z X Y zx xy cover
  · rcases le_total (mu X) (mu Z) with xz | zx
    · rw [swap₁.1,swap₁.2]; exact ordered_mixed_sharp_policy_flexible Y X Z yx xz cover
    · rcases le_total (mu Y) (mu Z) with yz | zy
      · rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2]
        exact ordered_mixed_sharp_policy_flexible Y Z X yz zx cover
      · rw [swap₁.1,swap₁.2,(hr3_swap Y X Z).2.1,(hr3_swap Y X Z).2.2,
          (hr3_swap Y Z X).1.1,(hr3_swap Y Z X).1.2]
        exact ordered_mixed_sharp_policy_flexible Z Y X zy yx cover


theorem integral_mixed_sharp_policy_flexible (cover : FlexibleCoverBox unit) {Ω Ξ Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : MeasureTheory.Measure Ω) (Qm : MeasureTheory.Measure Ξ) (S : MeasureTheory.Measure Γ)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Qm] [MeasureTheory.IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : MeasureTheory.Integrable X P) (iy : MeasureTheory.Integrable Y Qm) (iz : MeasureTheory.Integrable Z S)
    (px : ∀ ω, 0 ≤ X ω) (py : ∀ ω, 0 ≤ Y ω) (pz : ∀ ω, 0 ≤ Z ω) :
    (4/(4+exactK)) * rF (integralStage P X) (integralStage Qm Y) (integralStage S Z) ≤
      hF (integralStage P X) (integralStage Qm Y) (integralStage S Z) :=
  integral_inequality_of_finite P Qm S X Y Z hx hy hz ix iy iz px py pz
    (div_nonneg (by norm_num) (by linarith [exactK_nonneg])) (fun {_ _ _} X Y Z => all_mixed_sharp_policy_flexible X Y Z cover)
#print axioms all_mixed_sharp_policy_flexible
#print axioms integral_mixed_sharp_policy_flexible
end
end SharpIntervals

