import MathProofs.SequentialFixedStateShiftW36
import MathProofs.SequentialOracleSlopePrefixW36

open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2500000

def fixedStateJetInt (i : Fin 3) (a b w : ℝ) :=
  ∫ p, fixedStateJet i a b w p ∂gaussianRiskWindow

theorem fixedStateJet_first (a b w : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ fixedStateJet 0 t b w p) (fixedStateJet 1 a b w p) a := by
  simpa [fixedStateJet] using (shiftedPhi_deriv p.1 a p.2).const_mul (fixedStateWeight b w p.1 p.2)

theorem fixedStateJetInt_first (a b w : ℝ) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ fixedStateJetInt 0 t b w) (fixedStateJetInt 1 a b w) a := by
  unfold fixedStateJetInt
  let A := |a|+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=gaussianRiskWindow)
    (bound:=fun p : ℝ × ℝ ↦ (2*b)*gaussianJetEnvelope A p.2)
    (ε:=(1:ℝ)) (by norm_num)
    (Eventually.of_forall fun t ↦ (fixedStateJet_continuous 0 t b w hw).aestronglyMeasurable)
    (fixedStateJet_integrable 0 (by decide) a b w hb hw)
    (fixedStateJet_continuous 1 a b w hw).aestronglyMeasurable
    ?_ ((gaussianJetEnvelope_prod_integrable hA).const_mul (2*b))
    (Eventually.of_forall fun p t _ ↦ fixedStateJet_first t b w p)).2
  filter_upwards [gaussianRiskWindow_date] with p hp t ht
  have hU : p.1 ∈ Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2⟩
  have htA : |t| ≤ A := by
    rw [Metric.mem_ball,Real.dist_eq] at ht
    refine (le_of_eq (show |t| = |(t-a)+a| by ring_nf)).trans ((abs_add_le ..).trans ?_)
    dsimp [A]
    linarith only [ht]
  have hW := fixedStateWeight_bounds b w p.1 p.2 hb hU.1 hw
  have hT : ‖fixedStateWeight b w p.1 p.2‖ ≤ 2*b := by
    rw [Real.norm_eq_abs,abs_of_nonneg hW.1]
    have hu3 : p.1^3 ≤ 1 := by simpa using pow_le_pow_left₀ hU.1 hU.2 3
    simpa only [mul_one] using hW.2.trans (mul_le_mul_of_nonneg_left hu3 (mul_nonneg (by norm_num) hb))
  have hφ := (fixedGaussianBounds t A p.1 p.2 hU htA).2
  rw [show fixedStateJet 1 t b w p = fixedStateWeight b w p.1 p.2*shiftedPhi₁ p.1 t p.2 by rfl,norm_mul]
  exact mul_le_mul hT hφ (norm_nonneg _) (by positivity)

theorem integratedSaddleJet_first_fixed (a b w : ℝ) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) :
    integratedSaddleJet 1 a b w = integratedSaddleJet 1 a 0 (1/2)-fixedStateJetInt 0 a b w := by
  rw [jointRiskSplit_first a b w hb hw, fixedStateJetInt, fixedStateJet_zero_eq a b w hb hw]

theorem integratedSaddleJet_second_fixed (a b w : ℝ) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) :
    integratedSaddleJet 2 a b w = integratedSaddleJet 2 a 0 (1/2)-fixedStateJetInt 1 a b w := by
  have hJ := hasDerivAt_deriv_J_eval a b w hw
  have hO := hasDerivAt_deriv_J_eval a 0 (1/2) (by norm_num)
  have hS := fixedStateJetInt_first a b w hb hw
  have he : deriv (fun t ↦ J t b w) =
      fun t ↦ deriv (fun x ↦ J x 0 (1/2)) t-fixedStateJetInt 0 t b w := by
    funext t
    rw [(hasDerivAt_J_eval t b w hw).deriv,(hasDerivAt_J_eval t 0 (1/2) (by norm_num)).deriv]
    exact integratedSaddleJet_first_fixed t b w hb hw
  rw [he] at hJ
  exact hJ.unique (hO.sub hS)

theorem exactSaddleCurvature_prefix (a b w : ℝ) (ha : a ≠ 0) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) :
    integratedSaddleJet 2 a b w =
      2*oracleH a - 3*(oracleSlopePrefix a)/a^4 - fixedStateJetInt 1 a b w := by
  rw [integratedSaddleJet_second_fixed a b w hb hw, oracleSecond_prefix a ha]

#print axioms integratedSaddleJet_first_fixed
#print axioms exactSaddleCurvature_prefix
end
end MathProofs.SequentialRobustLearning
