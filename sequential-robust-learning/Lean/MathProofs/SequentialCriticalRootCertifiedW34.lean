import MathProofs.SequentialCriticalRootReadyW33
import MathProofs.SequentialSlopeEntropyLeftW33Certified
import MathProofs.SequentialSlopeEntropyRightW33Certified

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem original_critical_root_certified :
    ∃ b ∈ Ioo (2211/1000) (2212/1000), ∃ w ∈ Ioo (0:ℝ) 1, rootEquations b w :=
  original_critical_root_of_endpoint_certificates
    SlopeEntropyLeftW33.slope_entropy_certified SlopeEntropyRightW33.slope_entropy_certified

#print axioms original_critical_root_certified
end
end MathProofs.SequentialRobustLearning
