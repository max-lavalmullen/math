import MathProofs.CorrelationGapBlockNearestLarge
import MathProofs.CorrelationGapBlockRateLimit
import MathProofs.CorrelationGapBlockStabilityRate00
import MathProofs.CorrelationGapBlockStabilityRate01
import MathProofs.CorrelationGapBlockStabilityRate02
import MathProofs.CorrelationGapBlockStabilityRate03
import MathProofs.CorrelationGapBlockStabilityRate04
import MathProofs.CorrelationGapBlockStabilityRate05
import MathProofs.CorrelationGapBlockStabilityRate06
import MathProofs.CorrelationGapBlockStabilityRate07
import MathProofs.CorrelationGapBlockStabilityRate08
import MathProofs.CorrelationGapBlockStabilityRate09
import MathProofs.CorrelationGapBlockStabilityRate10
import MathProofs.CorrelationGapBlockStabilityRate11
import MathProofs.CorrelationGapBlockStabilityRate12
import MathProofs.CorrelationGapBlockStabilityRate13
import MathProofs.CorrelationGapBlockStabilityRate14
import MathProofs.CorrelationGapBlockStabilityRate15
import MathProofs.CorrelationGapBlockStabilityRate16
import MathProofs.CorrelationGapBlockStabilityRate17
import MathProofs.CorrelationGapBlockStabilityRate18
import MathProofs.CorrelationGapBlockStabilityRate19
import MathProofs.CorrelationGapBlockStabilityRate20
namespace MathProofs.CorrelationGapBlockGridReduction
open CertPoly Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 0
def residueLimit (r:Fin 21):ℝ:=
  if r=0 then 1620/49 else
  if r=1 then 648/23 else
  if r=2 then 54/1 else
  if r=3 then 648/23 else
  if r=4 then 1620/11 else
  if r=5 then 648/23 else
  if r=6 then 540/7 else
  if r=7 then 648/23 else
  if r=8 then 810/1 else
  if r=9 then 648/23 else
  if r=10 then 1620/17 else
  if r=11 then 648/23 else
  if r=12 then 1620/7 else
  if r=13 then 648/23 else
  if r=14 then 810/13 else
  if r=15 then 648/23 else
  if r=16 then 36/1 else
  if r=17 then 648/23 else
  if r=18 then 324/7 else
  if r=19 then 540/13 else
  if r=20 then 30/1 else
  0
theorem all_scaled_rate (r:Fin 21)(n:ℕ):
    |(n:ℝ)*(largeK r n/(largeL r n:ℝ)^2-residueLimit r)|≤3000:=by
  fin_cases r
  · exact Stability00.scaled_rate n
  · exact Stability01.scaled_rate n
  · exact Stability02.scaled_rate n
  · exact Stability03.scaled_rate n
  · exact Stability04.scaled_rate n
  · exact Stability05.scaled_rate n
  · exact Stability06.scaled_rate n
  · exact Stability07.scaled_rate n
  · exact Stability08.scaled_rate n
  · exact Stability09.scaled_rate n
  · exact Stability10.scaled_rate n
  · exact Stability11.scaled_rate n
  · exact Stability12.scaled_rate n
  · exact Stability13.scaled_rate n
  · exact Stability14.scaled_rate n
  · exact Stability15.scaled_rate n
  · exact Stability16.scaled_rate n
  · exact Stability17.scaled_rate n
  · exact Stability18.scaled_rate n
  · exact Stability19.scaled_rate n
  · exact Stability20.scaled_rate n
theorem residue_limits (r:Fin 21):
    Tendsto (fun n=>largeK r n/(largeL r n:ℝ)^2) atTop (𝓝 (residueLimit r)):=
  rate_implies_limit _ _ (all_scaled_rate r)
theorem residue_range (r:Fin 21):648/23≤residueLimit r∧residueLimit r≤810:=by
  fin_cases r
  · change (648:ℝ)/23≤(1620:ℝ)/49∧(1620:ℝ)/49≤810; norm_num
  · change (648:ℝ)/23≤(648:ℝ)/23∧(648:ℝ)/23≤810; norm_num
  · change (648:ℝ)/23≤(54:ℝ)/1∧(54:ℝ)/1≤810; norm_num
  · change (648:ℝ)/23≤(648:ℝ)/23∧(648:ℝ)/23≤810; norm_num
  · change (648:ℝ)/23≤(1620:ℝ)/11∧(1620:ℝ)/11≤810; norm_num
  · change (648:ℝ)/23≤(648:ℝ)/23∧(648:ℝ)/23≤810; norm_num
  · change (648:ℝ)/23≤(540:ℝ)/7∧(540:ℝ)/7≤810; norm_num
  · change (648:ℝ)/23≤(648:ℝ)/23∧(648:ℝ)/23≤810; norm_num
  · change (648:ℝ)/23≤(810:ℝ)/1∧(810:ℝ)/1≤810; norm_num
  · change (648:ℝ)/23≤(648:ℝ)/23∧(648:ℝ)/23≤810; norm_num
  · change (648:ℝ)/23≤(1620:ℝ)/17∧(1620:ℝ)/17≤810; norm_num
  · change (648:ℝ)/23≤(648:ℝ)/23∧(648:ℝ)/23≤810; norm_num
  · change (648:ℝ)/23≤(1620:ℝ)/7∧(1620:ℝ)/7≤810; norm_num
  · change (648:ℝ)/23≤(648:ℝ)/23∧(648:ℝ)/23≤810; norm_num
  · change (648:ℝ)/23≤(810:ℝ)/13∧(810:ℝ)/13≤810; norm_num
  · change (648:ℝ)/23≤(648:ℝ)/23∧(648:ℝ)/23≤810; norm_num
  · change (648:ℝ)/23≤(36:ℝ)/1∧(36:ℝ)/1≤810; norm_num
  · change (648:ℝ)/23≤(648:ℝ)/23∧(648:ℝ)/23≤810; norm_num
  · change (648:ℝ)/23≤(324:ℝ)/7∧(324:ℝ)/7≤810; norm_num
  · change (648:ℝ)/23≤(540:ℝ)/13∧(540:ℝ)/13≤810; norm_num
  · change (648:ℝ)/23≤(30:ℝ)/1∧(30:ℝ)/1≤810; norm_num
theorem smallest_residue_limit:residueLimit 1=648/23:=by rfl
theorem largest_residue_limit:residueLimit 8=810:=by norm_num [show residueLimit 8=(810:ℝ)/1 from rfl]
#print axioms all_scaled_rate
#print axioms residue_limits
#print axioms residue_range
#print axioms smallest_residue_limit
#print axioms largest_residue_limit
end
end MathProofs.CorrelationGapBlockGridReduction
