import MathProofs.SequentialFixedStateCurvatureW36

/-! A separated curvature bound: only the state term needs to be
enclosed uniformly on a strength slab. The two oracle quantities
come from evaluations at its left endpoint. -/
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem oraclePrefix_nonneg_w38 {a : ℝ} (ha : 0 ≤ a) : 0 ≤ oracleSlopePrefix a := by
  unfold oracleSlopePrefix
  exact intervalIntegral.integral_nonneg ha (fun t ht ↦
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.1 _)) (oracleH_nonneg t))

theorem oraclePrefix_mono_w38 {l a : ℝ} (hL : 0 ≤ l) (hA : l ≤ a) :
    oracleSlopePrefix l ≤ oracleSlopePrefix a := by
  let f (t : ℝ) := 2*t^3*oracleH t
  have hC : Continuous f := by
    have hH := continuous_oracleH
    dsimp [f]
    fun_prop
  have hE := intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (μ:=volume) (0:ℝ) l)
    (hC.intervalIntegrable (μ:=volume) l a)
  have hI := intervalIntegral.integral_nonneg (μ:=volume) (f:=f) hA (fun t ht ↦
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hL.trans ht.1) _)) (oracleH_nonneg t))
  unfold oracleSlopePrefix
  linarith only [hE,hI]

theorem actual_curvature_upper_of_point_oracle_w38 {a l r b w H P L : ℝ}
    (hl : 0 < l) (ha : a ∈ Icc l r) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1)
    (hH : oracleH l ≤ H) (hP : P ≤ oracleSlopePrefix l)
    (hL : L ≤ fixedStateJetInt 1 a b w) :
    integratedSaddleJet 2 a b w ≤ 2*H-3*P/r^4-L := by
  have ha0 := hl.trans_le ha.1
  have hr0 := ha0.trans_le ha.2
  have hA : oracleH a ≤ H := (oracleH_antitone_nonneg hl.le ha0.le ha.1).trans hH
  have hP' : P ≤ oracleSlopePrefix a := hP.trans (oraclePrefix_mono_w38 hl.le ha.1)
  have hPow := pow_le_pow_left₀ ha0.le ha.2 4
  have hD : (3*P)/r^4 ≤ (3*oracleSlopePrefix a)/a^4 :=
    div_le_div₀ (mul_nonneg (by norm_num) (oraclePrefix_nonneg_w38 ha0.le))
      (mul_le_mul_of_nonneg_left hP' (by norm_num)) (pow_pos ha0 _) hPow
  rw [exactSaddleCurvature_prefix a b w ha0.ne' hb hw]
  linarith only [hA,hD,hL]

#print axioms actual_curvature_upper_of_point_oracle_w38
end
end MathProofs.SequentialRobustLearning
