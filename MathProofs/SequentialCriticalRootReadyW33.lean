import MathProofs.SequentialRightEndpointWeightCertifiedW33

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem original_critical_root_of_endpoint_certificates
    (hL : ∀ w ∈ Icc (4787015/10000000) (4787024/10000000),
      (770:ℝ)/10^8 < integratedSaddleJet 1 (2211/1000) (2211/1000) w)
    (hR : ∀ w ∈ Icc (4787196/10000000) (4787206/10000000),
      integratedSaddleJet 1 (2212/1000) (2212/1000) w < -(171:ℝ)/10^7) :
    ∃ b ∈ Ioo (2211/1000) (2212/1000), ∃ w ∈ Ioo (0:ℝ) 1, rootEquations b w := by
  have h := endpointSlope_pair_of_certificates EntropyRightCenterW33.center_gap_entropy_certified hL hR
  exact stationary_equalizer_exists (by norm_num) (by norm_num) (by norm_num)
    ((by norm_num : (0:ℝ) < 770/10^8).trans h.1)
    (h.2.trans (by norm_num))

#print axioms original_critical_root_of_endpoint_certificates
end
end MathProofs.SequentialRobustLearning
