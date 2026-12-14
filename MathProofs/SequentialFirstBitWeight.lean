import MathProofs.SequentialRobustLearning

/-! Once contact support is known, the first positive bit identifies the
weight of the interior accuracy without an asymptotic approximation. -/
open MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem countProbability_first_positive (x : ℝ) : countProbability x 1 1 = 1/2 := by
  norm_num [countProbability,countLikelihood]
  ring

theorem countOracle_first_positive (x : ℝ) : countOracle x 1 1 = x/2 := by
  norm_num [countOracle,countLikelihood]
  ring_nf

theorem finiteBayes_twoPoint_first_bit (b w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    finiteBayes (twoPointPrior b w) 1 1 = w*b/2 := by
  unfold finiteBayes
  rw [integral_twoPointPrior b w hw.1 hw.2,integral_twoPointPrior b w hw.1 hw.2]
  simp only [countProbability_first_positive,countOracle_first_positive]
  have hD : (1-w)*(1/2:ℝ)+w*(1/2:ℝ) = 1/2 := by ring
  rw [hD]
  ring

theorem finiteBayes_twoPoint_weight_identified {b w v : ℝ} (hb : b ≠ 0)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (he : finiteBayes (twoPointPrior b w) 1 1 = finiteBayes (twoPointPrior b v) 1 1) :
    w = v := by
  rw [finiteBayes_twoPoint_first_bit b w hw,finiteBayes_twoPoint_first_bit b v hv] at he
  apply mul_right_cancel₀ hb
  linarith only [he]

#print axioms finiteBayes_twoPoint_weight_identified
end
end MathProofs.SequentialRobustLearning
