import MathProofs.SequentialLongCurvatureReplayW44
import MathProofs.SequentialOracleSparsePrefixW45
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2200000

theorem oraclePrefix_normalize_w45 {a : ℝ} (ha : 0 < a) :
    oracleSlopePrefix a/a^4 = ∫ u in (0:ℝ)..1, 2*u^3*oracleH (a*u) := by
  have E := intervalIntegral.integral_comp_mul_left
    (f:=fun t ↦ 2*t^3*oracleH t) (a:=(0:ℝ)) (b:=1) ha.ne'
  rw [mul_zero,mul_one] at E
  have E' : (∫ x in (0:ℝ)..1, 2*(a*x)^3*oracleH (a*x)) = oracleSlopePrefix a/a := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm,oracleSlopePrefix] using E
  have B : (∫ x in (0:ℝ)..1, 2*(a*x)^3*oracleH (a*x)) =
      a^3*(∫ x in (0:ℝ)..1, 2*x^3*oracleH (a*x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [B] at E'
  apply (div_eq_iff (pow_ne_zero _ ha.ne')).2
  field_simp [ha.ne'] at E'
  linear_combination -E'

theorem oracleNormalized_antitone_w45 {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    oracleSlopePrefix r/r^4 ≤ oracleSlopePrefix a/a^4 := by
  rw [oraclePrefix_normalize_w45 (ha.trans_le hr),oraclePrefix_normalize_w45 ha]
  have hC (s : ℝ) : Continuous (fun u : ℝ ↦ 2*u^3*oracleH (s*u)) := by
    have C := continuous_oracleH
    fun_prop
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hC r).intervalIntegrable _ _) ((hC a).intervalIntegrable _ _)
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (pow_nonneg hu.1 _))
  exact oracleH_antitone_nonneg (mul_nonneg ha.le hu.1)
    (mul_nonneg (ha.trans_le hr).le hu.1) (mul_le_mul_of_nonneg_right hr hu.1)

theorem actual_curvature_upper_of_normalized_w45 {a l r b w H P L : ℝ}
    (hl : 0 < l) (ha : a ∈ Icc l r) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1)
    (hH : oracleH l ≤ H) (hP : P ≤ oracleSlopePrefix r)
    (hL : L ≤ fixedStateJetInt 1 a b w) :
    integratedSaddleJet 2 a b w ≤ 2*H-3*P/r^4-L := by
  have ha0 := hl.trans_le ha.1
  have hr0 := ha0.trans_le ha.2
  have H₁ : oracleH a ≤ H := (oracleH_antitone_nonneg hl.le ha0.le ha.1).trans hH
  have P₁ : P/r^4 ≤ oracleSlopePrefix a/a^4 :=
    (div_le_div_of_nonneg_right hP (pow_nonneg hr0.le _)).trans
      (oracleNormalized_antitone_w45 ha0 ha.2)
  rw [exactSaddleCurvature_prefix a b w ha0.ne' hb hw]
  simp only [mul_div_assoc]
  linarith only [H₁,P₁,hL]

theorem actual_curvature_upper_of_normalized_long_w45 {a l r b w H P L : ℝ}
    (hl : 0 < l) (ha : a ∈ Icc l r) (haM : |a| ≤ 27/10)
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hH : oracleH l ≤ H) (hP : P ≤ oracleSlopePrefix r)
    (hL : L ≤ shiftFixedFirstQuadratureLongW44 a b w) :
    integratedSaddleJet 2 a b w ≤ 2*H-3*P/r^4-L+475/10^9 := by
  have T := actual_curvature_upper_of_normalized_w45 hl ha hb.1 hw hH hP
    (shiftedFixedFirst_from_long_rule_w44 haM hb hw hL)
  linarith only [T]

#print axioms oracleNormalized_antitone_w45
#print axioms actual_curvature_upper_of_normalized_long_w45
end
end MathProofs.SequentialRobustLearning
