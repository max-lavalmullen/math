import MathProofs.SequentialEndpointSlopeBracketsW33
import MathProofs.SequentialEntropyRightCenterW33Certified

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem rightEndpointWeight_certified :
    equalizerWeight rightEndpointW33 ∈ Icc (4787196/10000000) (4787206/10000000) :=
  rightEndpointWeight_of_center_gap EntropyRightCenterW33.center_gap_entropy_certified

#print axioms rightEndpointWeight_certified
end
end MathProofs.SequentialRobustLearning
