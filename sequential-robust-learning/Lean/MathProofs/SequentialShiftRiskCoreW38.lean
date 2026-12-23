import MathProofs.SequentialGaussianShiftState

/-! A translated representation of the actual risk: the two latent-state
density terms have equal integrals. Translate only after using this symmetry. -/
open scoped Topology
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1900000

def saddleRiskDiffW38 (a b w s z : ℝ) : ℝ :=
  gaussianOracle a s z-saddleForecast b w s z

theorem saddleRiskDiff_odd_w38 (a b w s z : ℝ) :
    saddleRiskDiffW38 a b w s (-z) = -saddleRiskDiffW38 a b w s z := by
  simp [saddleRiskDiffW38,saddleForecast_odd,gaussianOracle,mul_neg,Real.tanh_neg,neg_div]
  ring

theorem saddleRiskDiff_sq_bound_w38 (a b w s z : ℝ) (hw : w ∈ Ioo 0 1) :
    (saddleRiskDiffW38 a b w s z)^2 ≤ 1 :=
  square_sub_le_one_of_half (saddleForecast_bounded b w s z hw) (gaussianOracle_bounded a s z)

theorem continuous_saddleRiskDiff_w38 (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ saddleRiskDiffW38 a b w p.1 p.2) := by
  have hT : Continuous Real.tanh := by
    rw [show Real.tanh = (fun z : ℝ ↦ Real.sinh z/Real.cosh z) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')
  have hs := continuous_saddleForecast b w hw
  unfold saddleRiskDiffW38 gaussianOracle
  fun_prop (disch := first | positivity | norm_num)


end
end MathProofs.SequentialRobustLearning
