import MathProofs.OrderValueEqualMeansLocal
namespace OrderValue
noncomputable section

def quantLow (k e l u : ℝ) : ℝ :=
  1+(l+u)/2-2*k*(u-l)*e/(l+u)

def quantBranch (j : Fin 4) (k a b c : ℝ) : ℝ :=
  (if j.val<2 then quantLow k a b c else equalFrontierHigh k a b c)+
  (if j.val%2=0 then quantLow k b a c else equalFrontierHigh k b a c)+
  equalFrontierHigh k c a b

def equalFrontierOutsideMargin : ℝ :=
  3*(1-equalFrontierLambda/equalFrontierUpper)

theorem equalFrontier_upper_strict : equalFrontierLambda<equalFrontierUpper := by
  have sq := Real.sq_sqrt (show (0:ℝ)≤34 by norm_num)
  have q : Real.sqrt 34 < (6*equalFrontierUpper-23)/4 := by
    unfold equalFrontierUpper
    by_contra! H
    have hu : 0≤(6*(7720634596564/10^12:ℝ)-23)/4 := by norm_num
    have hc : ((6*(7720634596564/10^12:ℝ)-23)/4)^2>34 := by norm_num
    exact (not_lt_of_ge (le_of_eq sq)) (hc.trans_le (pow_le_pow_left₀ hu H 2))
  unfold equalFrontierLambda
  linarith

theorem equalFrontierOutsideMargin_pos : 0<equalFrontierOutsideMargin := by
  have p : 0<equalFrontierUpper := by norm_num [equalFrontierUpper]
  unfold equalFrontierOutsideMargin
  exact mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one p).2 equalFrontier_upper_strict))

theorem quantBranch_interp (j : Fin 4) (k K a b c : ℝ) (hK : K ≠ 0) :
    quantBranch j k a b c = (k/K)*quantBranch j K a b c+(1-k/K)*quantBranch j 0 a b c := by
  unfold quantBranch
  by_cases A : j.val<2 <;> by_cases B : j.val%2=0 <;>
    simp only [A,B,if_true,if_false,quantLow,equalFrontierHigh]
  all_goals field_simp [hK] <;> ring

private theorem low0_ge_one (e l u : ℝ) (hl : 0≤l) (hu : 0≤u) :
    1≤quantLow 0 e l u := by
  unfold quantLow
  simp only [mul_zero,zero_mul,zero_div,sub_zero]
  linarith

private theorem high0_ge_one (e l u : ℝ) (he : 0≤e) (hl : 0≤l) (hu : 0≤u) :
    1≤equalFrontierHigh 0 e l u := by
  unfold equalFrontierHigh
  simp only [zero_mul,add_zero]
  nlinarith only [he,mul_nonneg he (add_nonneg hl hu)]

theorem quantBranch_zero_ge_three (j : Fin 4) {a b c : ℝ} (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c) :
    3≤quantBranch j 0 a b c := by
  unfold quantBranch
  by_cases A : j.val<2 <;> by_cases B : j.val%2=0 <;>
    simp only [A,B,if_true,if_false]
  · linarith only [low0_ge_one a b c b0 c0,low0_ge_one b a c a0 c0,high0_ge_one c a b c0 a0 b0]
  · linarith only [low0_ge_one a b c b0 c0,high0_ge_one b a c b0 a0 c0,high0_ge_one c a b c0 a0 b0]
  · linarith only [high0_ge_one a b c a0 b0 c0,low0_ge_one b a c a0 c0,high0_ge_one c a b c0 a0 b0]
  · linarith only [high0_ge_one a b c a0 b0 c0,high0_ge_one b a c b0 a0 c0,high0_ge_one c a b c0 a0 b0]

theorem quantBranch_poly_identity (j : Fin 4) (k a b c : ℝ)
    (sbc : 0<b+c) (sac : 0<a+c) :
    equalFrontierPoly j k a b c=quantBranch j k a b c*((b+c)*(a+c)) := by
  unfold equalFrontierPoly quantBranch
  by_cases A : j.val<2 <;> by_cases B : j.val%2=0 <;> simp only [A,B,if_true,if_false,quantLow]
  all_goals (try field_simp [sbc.ne',sac.ne']) <;> ring

private lemma quantLow_le_env {k e l u : ℝ} (p : 0<l+u) :
    quantLow k e l u ≤ equalStageEnvelope (4*k) e (1+l) (1+u) := by
  have h : 1<((1+l)+(1+u))/2 := by linarith
  unfold equalStageEnvelope
  dsimp
  rw [if_pos h]
  apply le_trans _ (le_max_left _ _)
  unfold quantLow
  have n : l+u≠0 := ne_of_gt p
  rw [show 4*(((1+l)+(1+u))/2-1)=2*(l+u) by ring]
  apply le_of_eq
  field_simp [n]
  <;> ring

private lemma quantHigh_le_env (k e l u : ℝ) :
    equalFrontierHigh k e l u ≤ equalStageEnvelope (4*k) e (1+l) (1+u) := by
  have H : equalFrontierHigh k e l u =
      ((1+l)+(1+u))/2+e-((((1+l)+(1+u))/2)-1+4*k*((1+u-(1+l))/4))*(1-e) := by
    unfold equalFrontierHigh
    ring
  unfold equalStageEnvelope
  dsimp only
  rw [H]
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem quantBranch_le_envelope (j : Fin 4) (k a b c : ℝ) (sbc : 0<b+c) (sac : 0<a+c) :
    quantBranch j k a b c ≤
    equalStageEnvelope (4*k) a (1+b) (1+c)+
    equalStageEnvelope (4*k) b (1+a) (1+c)+
    equalStageEnvelope (4*k) c (1+a) (1+b) := by
  unfold quantBranch
  by_cases A : j.val<2 <;> by_cases B : j.val%2=0 <;> simp only [A,B,if_true,if_false]
  · exact add_le_add (add_le_add (quantLow_le_env sbc) (quantLow_le_env sac)) (quantHigh_le_env k c a b)
  · exact add_le_add (add_le_add (quantLow_le_env sbc) (quantHigh_le_env k b a c)) (quantHigh_le_env k c a b)
  · exact add_le_add (add_le_add (quantHigh_le_env k a b c) (quantLow_le_env sac)) (quantHigh_le_env k c a b)
  · exact add_le_add (add_le_add (quantHigh_le_env k a b c) (quantHigh_le_env k b a c)) (quantHigh_le_env k c a b)

/-- A nonnegative polynomial certificate at the strictly larger rational parameter
implies a uniform positive slack at the actual sharp parameter. -/
theorem equal_frontier_polynomial_margin {a b c : ℝ} (a0 : 0≤a) (b0 : 0≤b) (cp : 0<c)
    (j : Fin 4) (h : 0≤equalFrontierPoly j equalFrontierUpper a b c) :
    equalFrontierOutsideMargin ≤ equalStageEnvelope (4*equalFrontierLambda) a (1+b) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) b (1+a) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) c (1+a) (1+b) := by
  have sbc : 0<b+c := by linarith
  have sac : 0<a+c := by linarith
  have Kp : 0<equalFrontierUpper := by norm_num [equalFrontierUpper]
  have kp : 0≤equalFrontierLambda := by linarith [equalFrontier_lambda_range.1]
  rw [quantBranch_poly_identity j _ a b c sbc sac] at h
  have hK := nonneg_of_mul_nonneg_left h (mul_pos sbc sac)
  have J := quantBranch_zero_ge_three j a0 b0 cp.le
  apply le_trans _ (quantBranch_le_envelope j equalFrontierLambda a b c sbc sac)
  rw [quantBranch_interp j _ _ a b c Kp.ne']
  have x0 := div_nonneg kp Kp.le
  have x1 := (div_lt_one Kp).mpr equalFrontier_upper_strict
  have M := mul_le_mul_of_nonneg_left J (sub_nonneg.mpr x1.le)
  unfold equalFrontierOutsideMargin
  linarith only [M,mul_nonneg x0 hK]

#print axioms equalFrontier_upper_strict
#print axioms equalFrontierOutsideMargin_pos
#print axioms quantBranch_interp
#print axioms equal_frontier_polynomial_margin
end
end OrderValue
