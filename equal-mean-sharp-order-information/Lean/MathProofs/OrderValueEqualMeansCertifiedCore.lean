import MathProofs.OrderValueEqualMeansTransfer
import MathProofs.OrderValueEqualMeansUpperSharp
import MathProofs.OrderValueScale

namespace OrderValue
noncomputable section

theorem equal_frontier_full_envelope_from (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor) (a b c : ℝ)
    (a0 : 1≤a) (a1 : a≤2) (b0 : 1≤b) (b1 : b≤2) (c0 : 1≤c) (c1 : c≤2) :
      0 ≤ equalStageEnvelope (4*equalFrontierLambda) (a-1) (min b c) (max b c)+
        equalStageEnvelope (4*equalFrontierLambda) (b-1) (min c a) (max c a)+
        equalStageEnvelope (4*equalFrontierLambda) (c-1) (min a b) (max a b) := by
  have H := frontier_general_from_tensor cov
    (show 0≤a-1 by linarith) (show a-1≤1 by linarith)
    (show 0≤b-1 by linarith) (show b-1≤1 by linarith)
    (show 0≤c-1 by linarith) (show c-1≤1 by linarith)
  simpa only [symFrontierSum,min_sub_sub_right,max_sub_sub_right,
    show ∀ x : ℝ, 1+(x-1)=x by intro x; ring] using H

theorem equal_frontier_retention_constant :
    (4*equalFrontierLambda)/(4*equalFrontierLambda+1)=(26+8*Real.sqrt 34)/75 := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤34 by norm_num)
  have hn : 4*equalFrontierLambda+1 ≠ 0 := ne_of_gt (by linarith [equalFrontier_lambda_range.1])
  field_simp [hn]
  unfold equalFrontierLambda
  linear_combination (-64/3:ℝ)*hs

theorem equal_frontier_unit_lower_from (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor) {n m k : ℕ} (A : Law n) (B : Law m) (C : Law k)
    (a : mu A=1) (b : mu B=1) (c : mu C=1) :
    ((26+8*Real.sqrt 34)/75)*rF (stop A) (stop B) (stop C)≤hF (stop A) (stop B) (stop C) := by
  have k0 : 0≤4*equalFrontierLambda := by linarith [equalFrontier_lambda_range.1]
  have H := equal_unit_ratio_of_envelope k0 (equal_frontier_full_envelope_from cov) A B C a b c
  rw [←equal_frontier_retention_constant]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by linarith)).2 (by simpa only [mul_comm (hF (stop A) (stop B) (stop C))] using H)

private lemma H_id {n m k : ℕ} (A : Law n) (B : Law m) (C : Law k) :
    hF (stop A) (stop B) (stop C)=H3 A B C := by
  rw [hF_stop,hiddenThree_value]

private lemma R_id {n m k : ℕ} (A : Law n) (B : Law m) (C : Law k) :
    rF (stop A) (stop B) (stop C)=R3 A B C := by
  rw [rF_stop,revealedThree_value]

theorem equal_frontier_finite_lower_from (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {n m k : ℕ} (A : Law n) (B : Law m) (C : Law k) (ab : mu B=mu A) (ac : mu C=mu A) :
    ((26+8*Real.sqrt 34)/75)*rF (stop A) (stop B) (stop C)≤hF (stop A) (stop B) (stop C) := by
  rw [H_id,R_id]
  rcases eq_or_lt_of_le (mu_nonneg A) with h | h
  · have R := r3_le_μsum A B C
    have Hp := h3_nonneg A B C
    have ρ : 0≤(26+8*Real.sqrt 34)/75 := by positivity
    exact (mul_nonpos_of_nonneg_of_nonpos ρ (by linarith only [R,ab,ac,h])).trans Hp
  · let s := (mu A)⁻¹
    have sp : 0<s := inv_pos.mpr h
    have E : s*mu A=1 := inv_mul_cancel₀ h.ne'
    have na : mu (scaleLaw s sp.le A)=1 := by rwa [mu_scale]
    have nb : mu (scaleLaw s sp.le B)=1 := by rwa [mu_scale,ab]
    have nc : mu (scaleLaw s sp.le C)=1 := by rwa [mu_scale,ac]
    have H := equal_frontier_unit_lower_from cov (scaleLaw s sp.le A) (scaleLaw s sp.le B)
      (scaleLaw s sp.le C) na nb nc
    rw [H_id,R_id,h3_scale,r3_scale] at H
    apply le_of_mul_le_mul_left _ sp
    convert H using 1 <;> ring

theorem equal_frontier_integrable_lower_from (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : MeasureTheory.Measure Ω) (Q : MeasureTheory.Measure Ξ) (S : MeasureTheory.Measure Γ)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
    [MeasureTheory.IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : MeasureTheory.Integrable X P) (iy : MeasureTheory.Integrable Y Q)
    (iz : MeasureTheory.Integrable Z S)
    (px : ∀ᵐ x ∂P,0≤X x) (py : ∀ᵐ x ∂Q,0≤Y x) (pz : ∀ᵐ x ∂S,0≤Z x)
    (ab : integralStage Q Y 0=integralStage P X 0)
    (ac : integralStage S Z 0=integralStage P X 0) :
    ((26+8*Real.sqrt 34)/75)*rF (integralStage P X) (integralStage Q Y) (integralStage S Z)≤
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  obtain ⟨A,B,C,ma,mb,mc,h,r⟩ := integral_three_exact_three_point_equal_means_ae
    P Q S X Y Z hx hy hz ix iy iz px py pz ab ac
  rw [←h,←r]
  exact equal_frontier_finite_lower_from cov A B C (mb.trans (ab.trans ma.symm))
    (mc.trans (ac.trans ma.symm))

#print axioms equal_frontier_integrable_lower_from
#print axioms equal_frontier_unit_lower_from
end
end OrderValue
