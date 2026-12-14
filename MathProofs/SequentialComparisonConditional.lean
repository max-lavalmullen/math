import MathProofs.SequentialGaussianDateValue
import MathProofs.SequentialGaussianTerminalExistence
import MathProofs.SequentialFiniteRepeatedComparison

/-! The comparison proposition follows from the same two-contact
Gaussian saddle used in the main theorem. No terminal CLT or terminal
least-favorable-prior convergence is needed. -/
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem publishedComparisonClaim_of_contact_saddle {A b w : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A))
    (hb : 0 < b) (hw : w ∈ Ioo 0 1)
    (hRep : scaledGaussianPrior ν = twoPointPrior b w)
    (hpos : 0 < gaussianValue)
    (h0 : J 0 b w = gaussianValue) (h1 : J b b w = gaussianValue) :
    publishedComparisonClaim := by
  refine ⟨hpos,strict_terminal_value_of_contact_values hb hw hpos h0 h1,
    exists_gaussianTerminalMinimax,fun d hd ↦ repeated_strict_of_contact_values hb hw h0 h1 hd.1,?_⟩
  intro d hd
  apply repeatedTerminal_strict_liminf_of_twoPoint_saddle ν hb hw hRep _ d hd
  rw [hRep]
  unfold gaussianBayesValue
  have hG : gaussianBayes (twoPointPrior b w) = saddleForecast b w := by
    funext s z
    exact gaussianBayes_twoPointPrior b w s z hw.1 hw.2
  rw [hG]
  rw [integral_twoPointPrior b w hw.1.le hw.2.le]
  change (1-w)*J 0 b w+w*J b b w = gaussianValue
  rw [h0,h1]
  ring

#print axioms publishedComparisonClaim_of_contact_saddle

end
end MathProofs.SequentialRobustLearning
