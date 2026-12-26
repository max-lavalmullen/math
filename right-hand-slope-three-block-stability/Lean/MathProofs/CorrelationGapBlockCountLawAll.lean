import MathProofs.CorrelationGapBlockCountLawSmall02
import MathProofs.CorrelationGapBlockCountLawSmall07
import MathProofs.CorrelationGapBlockCountLawSmall12
import MathProofs.CorrelationGapBlockCountLawSmall17
import MathProofs.CorrelationGapBlockCountLawSmall22
import MathProofs.CorrelationGapBlockCountLawSmall27
import MathProofs.CorrelationGapBlockCountLawSmall32
import MathProofs.CorrelationGapBlockCountLawSmall37
import MathProofs.CorrelationGapBlockCountLawSmall42
import MathProofs.CorrelationGapBlockCountLawSmall47
import MathProofs.CorrelationGapBlockCountLawSmall52
import MathProofs.CorrelationGapBlockCountLawSmall57
import MathProofs.CorrelationGapBlockCountLawSmall62
import MathProofs.CorrelationGapBlockCountLawSmall67
import MathProofs.CorrelationGapBlockCountLawLarge
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def smallCounts (u:Fin 70):Fin 4→Fin 3→ℕ:=![Small2.counts,Small3.counts,Small4.counts,Small5.counts,Small6.counts,Small7.counts,Small8.counts,Small9.counts,Small10.counts,Small11.counts,Small12.counts,Small13.counts,Small14.counts,Small15.counts,Small16.counts,Small17.counts,Small18.counts,Small19.counts,Small20.counts,Small21.counts,Small22.counts,Small23.counts,Small24.counts,Small25.counts,Small26.counts,Small27.counts,Small28.counts,Small29.counts,Small30.counts,Small31.counts,Small32.counts,Small33.counts,Small34.counts,Small35.counts,Small36.counts,Small37.counts,Small38.counts,Small39.counts,Small40.counts,Small41.counts,Small42.counts,Small43.counts,Small44.counts,Small45.counts,Small46.counts,Small47.counts,Small48.counts,Small49.counts,Small50.counts,Small51.counts,Small52.counts,Small53.counts,Small54.counts,Small55.counts,Small56.counts,Small57.counts,Small58.counts,Small59.counts,Small60.counts,Small61.counts,Small62.counts,Small63.counts,Small64.counts,Small65.counts,Small66.counts,Small67.counts,Small68.counts,Small69.counts,Small70.counts,Small71.counts] u
def smallWeights (u:Fin 70):Fin 4→ℝ:=![Small2.weights,Small3.weights,Small4.weights,Small5.weights,Small6.weights,Small7.weights,Small8.weights,Small9.weights,Small10.weights,Small11.weights,Small12.weights,Small13.weights,Small14.weights,Small15.weights,Small16.weights,Small17.weights,Small18.weights,Small19.weights,Small20.weights,Small21.weights,Small22.weights,Small23.weights,Small24.weights,Small25.weights,Small26.weights,Small27.weights,Small28.weights,Small29.weights,Small30.weights,Small31.weights,Small32.weights,Small33.weights,Small34.weights,Small35.weights,Small36.weights,Small37.weights,Small38.weights,Small39.weights,Small40.weights,Small41.weights,Small42.weights,Small43.weights,Small44.weights,Small45.weights,Small46.weights,Small47.weights,Small48.weights,Small49.weights,Small50.weights,Small51.weights,Small52.weights,Small53.weights,Small54.weights,Small55.weights,Small56.weights,Small57.weights,Small58.weights,Small59.weights,Small60.weights,Small61.weights,Small62.weights,Small63.weights,Small64.weights,Small65.weights,Small66.weights,Small67.weights,Small68.weights,Small69.weights,Small70.weights,Small71.weights] u
def smallMass (u:Fin 70):ℝ:=![27,21,27,297,41,45,408,297,189,20241,153,42849,58059,291,34683,58014,114,4905,236163,1749,359505,194583,303,94401,166395,2925,154071,533835,189,238329,757125,4743,165255,446805,453,1426725,2993313,2193,752571,4165287,264,5141439,5357109,8715,2178153,3569778,603,408969,9332421,11151,3697155,5739066,6381,3382947,520479,4629,8507889,17545515,2613,5088141,5440509,16923,2087091,5149881,9447,9824895,31329753,20259,2375145,37769205] u
theorem small_base_optimal_count_law (u:Fin 70)(hne:u.val+2≠12)(q:Law (Ground 3 (u.val+2)))
    (hq:IsPI q (fun _=>1/3))(E:expect q coverage=threeOpt (u.val+2)):
    CountLawResult q (smallCounts u) (smallWeights u) (smallMass u):=by
  fin_cases u
  · exact Small2.optimal_count_law q hq E
  · exact Small3.optimal_count_law q hq E
  · exact Small4.optimal_count_law q hq E
  · exact Small5.optimal_count_law q hq E
  · exact Small6.optimal_count_law q hq E
  · exact Small7.optimal_count_law q hq E
  · exact Small8.optimal_count_law q hq E
  · exact Small9.optimal_count_law q hq E
  · exact Small10.optimal_count_law q hq E
  · exact Small11.optimal_count_law q hq E
  · exact (hne rfl).elim
  · exact Small13.optimal_count_law q hq E
  · exact Small14.optimal_count_law q hq E
  · exact Small15.optimal_count_law q hq E
  · exact Small16.optimal_count_law q hq E
  · exact Small17.optimal_count_law q hq E
  · exact Small18.optimal_count_law q hq E
  · exact Small19.optimal_count_law q hq E
  · exact Small20.optimal_count_law q hq E
  · exact Small21.optimal_count_law q hq E
  · exact Small22.optimal_count_law q hq E
  · exact Small23.optimal_count_law q hq E
  · exact Small24.optimal_count_law q hq E
  · exact Small25.optimal_count_law q hq E
  · exact Small26.optimal_count_law q hq E
  · exact Small27.optimal_count_law q hq E
  · exact Small28.optimal_count_law q hq E
  · exact Small29.optimal_count_law q hq E
  · exact Small30.optimal_count_law q hq E
  · exact Small31.optimal_count_law q hq E
  · exact Small32.optimal_count_law q hq E
  · exact Small33.optimal_count_law q hq E
  · exact Small34.optimal_count_law q hq E
  · exact Small35.optimal_count_law q hq E
  · exact Small36.optimal_count_law q hq E
  · exact Small37.optimal_count_law q hq E
  · exact Small38.optimal_count_law q hq E
  · exact Small39.optimal_count_law q hq E
  · exact Small40.optimal_count_law q hq E
  · exact Small41.optimal_count_law q hq E
  · exact Small42.optimal_count_law q hq E
  · exact Small43.optimal_count_law q hq E
  · exact Small44.optimal_count_law q hq E
  · exact Small45.optimal_count_law q hq E
  · exact Small46.optimal_count_law q hq E
  · exact Small47.optimal_count_law q hq E
  · exact Small48.optimal_count_law q hq E
  · exact Small49.optimal_count_law q hq E
  · exact Small50.optimal_count_law q hq E
  · exact Small51.optimal_count_law q hq E
  · exact Small52.optimal_count_law q hq E
  · exact Small53.optimal_count_law q hq E
  · exact Small54.optimal_count_law q hq E
  · exact Small55.optimal_count_law q hq E
  · exact Small56.optimal_count_law q hq E
  · exact Small57.optimal_count_law q hq E
  · exact Small58.optimal_count_law q hq E
  · exact Small59.optimal_count_law q hq E
  · exact Small60.optimal_count_law q hq E
  · exact Small61.optimal_count_law q hq E
  · exact Small62.optimal_count_law q hq E
  · exact Small63.optimal_count_law q hq E
  · exact Small64.optimal_count_law q hq E
  · exact Small65.optimal_count_law q hq E
  · exact Small66.optimal_count_law q hq E
  · exact Small67.optimal_count_law q hq E
  · exact Small68.optimal_count_law q hq E
  · exact Small69.optimal_count_law q hq E
  · exact Small70.optimal_count_law q hq E
  · exact Small71.optimal_count_law q hq E
theorem small_optimal_count_law (L:ℕ)(hL:2≤L)(hL':L<72)(hne:L≠12)(q:Law (Ground 3 L))
    (hq:IsPI q (fun _=>1/3))(E:expect q coverage=threeOpt L):
    let u:Fin 70:=⟨L-2,by omega⟩
    CountLawResult q (smallCounts u) (smallWeights u) (smallMass u):=by
  let u:Fin 70:=⟨L-2,by omega⟩
  have A:u.val+2=L:=by change L-2+2=L;omega
  have B:u.val+2≠12:=by rw [A];exact hne
  exact transfer_count_law A (smallCounts u) (smallWeights u) (smallMass u) (small_base_optimal_count_law u B) q hq E
#print axioms small_optimal_count_law
end
end MathProofs.CorrelationGapBlockGridReduction
