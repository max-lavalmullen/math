import MathProofs.CorrelationGapBlockEndpointNextException
import MathProofs.CorrelationGapBlockEndpointNextProperty
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Small12
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

theorem exceptional_next_segment:SharpNextSegment 12 (29744/7) (208/1701) (5720/21):=by
  refine ⟨exceptional_distance_range,by norm_num,by norm_num,by norm_num,by norm_num,
    (nextEnd-nextStart)/15552,by norm_num [nextEnd,nextStart],?_⟩
  intro g h h'
  let G:ℝ:=15552*g
  have H:nextStart≤G:=by unfold G;norm_num [nextStart] at h ⊢;linarith
  have H':G≤nextEnd:=by unfold G;norm_num [nextEnd,nextStart] at h' ⊢;linarith
  have E:nextLine G=208/1701+5720/21*(g-(208/1701)/(29744/7)):=by
    unfold G nextLine
    ring
  rw [←E]
  constructor
  · intro q hq eq
    exact next_exception_upper G H H' q hq (by rw [eq])
  · obtain ⟨q,hq,eq,F⟩:=next_exception_witness G H H'
    exact ⟨q,hq,by unfold G at eq;linarith,F⟩

#print axioms exceptional_next_segment
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly
