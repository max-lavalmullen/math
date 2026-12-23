import MathProofs.SequentialGapWideCertifiedW33

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1500000

def leftEndpointW33 : Ioi (0:ℝ) := ⟨2211/1000,by norm_num⟩
def rightEndpointW33 : Ioi (0:ℝ) := ⟨2212/1000,by norm_num⟩

theorem leftEndpointWeight_certified :
    equalizerWeight leftEndpointW33 ∈ Icc (4787015/10000000) (4787024/10000000) := by
  refine Ioo_subset_Icc_self (equalizerWeight_between leftEndpointW33 (by norm_num) (by norm_num) ?_ ?_)
  · exact (by norm_num : (0:ℝ) < 718/10^10).trans GapShortLiterals.first_endpoint_gap_certified
  · have hU := first_endpoint_gap_upper_of_rows GapShortLiterals.firstEndpointRows
    have hW := WeightSharpened.gapWeight_uniformSecant_certified
      (b := (2211:ℝ)/1000) (l := (4787015:ℝ)/10000000) (r := (4787024:ℝ)/10000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change contactDifference (2211/1000) (4787024/10000000) -
      contactDifference (2211/1000) (4787015/10000000) ≤ _ at hW
    change contactDifference (2211/1000) (4787015/10000000) < (904:ℝ)/10^10 at hU
    change contactDifference (2211/1000) (4787024/10000000) < 0
    linarith only [hU,hW]

theorem rightEndpointWeight_of_center_gap
    (hCenter : contactDifference (2212/1000) (4787201/10000000) ∈
      Ioo (-(2/10^8)) (2/10^8)) :
    equalizerWeight rightEndpointW33 ∈ Icc (4787196/10000000) (4787206/10000000) := by
  have hL := WeightSharpened.gapWeight_uniformSecant_certified
    (b := (2212:ℝ)/1000) (l := (4787196:ℝ)/10000000) (r := (4787201:ℝ)/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR := WeightSharpened.gapWeight_uniformSecant_certified
    (b := (2212:ℝ)/1000) (l := (4787201:ℝ)/10000000) (r := (4787206:ℝ)/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change contactDifference (2212/1000) (4787201/10000000) -
    contactDifference (2212/1000) (4787196/10000000) ≤ _ at hL
  change contactDifference (2212/1000) (4787206/10000000) -
    contactDifference (2212/1000) (4787201/10000000) ≤ _ at hR
  have hCL := hCenter.1
  have hCR := hCenter.2
  refine Ioo_subset_Icc_self (equalizerWeight_between rightEndpointW33 (by norm_num) (by norm_num) ?_ ?_)
  · change 0 < contactDifference (2212/1000) (4787196/10000000)
    linarith only [hL,hCL]
  · change contactDifference (2212/1000) (4787206/10000000) < 0
    linarith only [hR,hCR]

theorem endpointSlope_pair_of_certificates
    (hCenter : contactDifference (2212/1000) (4787201/10000000) ∈
      Ioo (-(2/10^8)) (2/10^8))
    (hLeft : ∀ w ∈ Icc (4787015/10000000) (4787024/10000000),
      (770:ℝ)/10^8 < integratedSaddleJet 1 (2211/1000) (2211/1000) w)
    (hRight : ∀ w ∈ Icc (4787196/10000000) (4787206/10000000),
      integratedSaddleJet 1 (2212/1000) (2212/1000) w < -(171:ℝ)/10^7) :
    (770:ℝ)/10^8 < contactSlope leftEndpointW33 ∧
      contactSlope rightEndpointW33 < -(171:ℝ)/10^7 := by
  have hL := hLeft _ leftEndpointWeight_certified
  have hR := hRight _ (rightEndpointWeight_of_center_gap hCenter)
  have he (b : Ioi (0:ℝ)) :
      contactSlope b = integratedSaddleJet 1 b b (equalizerWeight b) :=
    (hasDerivAt_J_eval b b (equalizerWeight b) (equalizerWeight_spec b).1).deriv
  rw [he,he]
  exact ⟨hL,hR⟩

#print axioms leftEndpointWeight_certified
#print axioms rightEndpointWeight_of_center_gap
#print axioms endpointSlope_pair_of_certificates
end
end MathProofs.SequentialRobustLearning
