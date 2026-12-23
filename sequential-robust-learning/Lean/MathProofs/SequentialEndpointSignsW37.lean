import MathProofs.SequentialCriticalRootCertifiedW34

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem checked_endpoint_slope_pair_w37 :
    0 < contactSlope ⟨2211/1000,by norm_num⟩ ∧
      contactSlope ⟨2212/1000,by norm_num⟩ < 0 := by
  have h := endpointSlope_pair_of_certificates EntropyRightCenterW33.center_gap_entropy_certified
    SlopeEntropyLeftW33.slope_entropy_certified SlopeEntropyRightW33.slope_entropy_certified
  exact ⟨(by norm_num : (0:ℝ) < 770/10^8).trans h.1,h.2.trans (by norm_num)⟩

#print axioms checked_endpoint_slope_pair_w37
end
end MathProofs.SequentialRobustLearning
