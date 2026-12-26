import MathProofs.CorrelationGapBlockEndpointNextFinite125
import MathProofs.CorrelationGapBlockEndpointTVFinite125
import MathProofs.CorrelationGapBlockEndpointNextProperty
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def nextSlope:ℝ:=nextGamma*coeff.e*(125:ℝ)^3
theorem next_actual_segment:SharpNextSegment 125 sharpK tvCap nextSlope:=by
  apply next_segment_from_fixed sharpK tvCap nextSlope (coeff.e*(125:ℝ)^3) nextGamma (nextBeta*w nextIndex)
    nextGapStart (nextGapEnd-nextGapStart) (basisMass c w)
  · exact sharp_distance_from_fixed sharpK tvCap (basisMass c w) sharp_stability.1 nearest sharp_tv_range
  · norm_num [sharpK]
  · norm_num [tvCap]
  · norm_num [nextSlope,nextGamma,coeff,integerCoeff]
  · norm_num [nextSlope,nextGamma,coeff,integerCoeff,sharpK]
  · norm_num [coeff,integerCoeff]
  · norm_num [nextGapStart,nextGapEnd]
  · norm_num [nextGapStart,coeff,integerCoeff,tvCap,sharpK]
  · unfold nextSlope;ring
  · norm_num [nextGamma,nextGapStart,nextBeta,w,weights,nextIndex,tvCap]
  · exact sharp_stability.1
  · apply basis_attained_optimal (by decide) coeff epos optimum c w
    · intro i;fin_cases i <;> norm_num [w,weights]
    · rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass
    · exact panelGrid_zero counts mass.count_le zero
  · intro G hG hG'
    have hG'':G≤nextGapEnd:=by linarith
    exact endpoint_next_exact G hG hG''
#print axioms next_actual_segment
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
