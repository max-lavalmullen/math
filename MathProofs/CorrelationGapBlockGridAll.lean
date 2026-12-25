import MathProofs.CorrelationGapBlockGridLarge
import MathProofs.CorrelationGapBlockGridOne
import MathProofs.CorrelationGapBlockGridSmall02
import MathProofs.CorrelationGapBlockGridSmall07
import MathProofs.CorrelationGapBlockGridSmall12
import MathProofs.CorrelationGapBlockGridSmall17
import MathProofs.CorrelationGapBlockGridSmall22
import MathProofs.CorrelationGapBlockGridSmall27
import MathProofs.CorrelationGapBlockGridSmall32
import MathProofs.CorrelationGapBlockGridSmall37
import MathProofs.CorrelationGapBlockGridSmall42
import MathProofs.CorrelationGapBlockGridSmall47
import MathProofs.CorrelationGapBlockGridSmall52
import MathProofs.CorrelationGapBlockGridSmall57
import MathProofs.CorrelationGapBlockGridSmall62
import MathProofs.CorrelationGapBlockGridSmall67
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
def smallValue (u:Fin 71):ℝ:=![(7:ℝ)/9,(20:ℝ)/27,(139:ℝ)/189,(209:ℝ)/288,(991:ℝ)/1375,(797:ℝ)/1107,(2213:ℝ)/3087,(37337:ℝ)/52224,(521:ℝ)/729,(3209:ℝ)/4500,(1744181:ℝ)/2449161,(173:ℝ)/243,(190709:ℝ)/268203,(2021165:ℝ)/2844891,(5581:ℝ)/7857,(95479:ℝ)/134528,(1321403:ℝ)/1862894,(2183:ℝ)/3078,(1255103:ℝ)/1770705,(4183171:ℝ)/5904075,(33455:ℝ)/47223,(228179:ℝ)/322223,(72869075:ℝ)/102934407,(5791:ℝ)/8181,(818629:ℝ)/1156875,(19894012:ℝ)/28120755,(55867:ℝ)/78975,(2248037:ℝ)/3178728,(105814657:ℝ)/149651745,(3608:ℝ)/5103,(593039:ℝ)/838953,(136988371:ℝ)/193824000,(90505:ℝ)/128061,(11737943:ℝ)/16611720,(11048537:ℝ)/15638175,(8641:ℝ)/12231,(55187291:ℝ)/78127461,(763211959:ℝ)/1080585993,(41819:ℝ)/59211,(8748137:ℝ)/12388000,(1648022785:ℝ)/2333949149,(5033:ℝ)/7128,(231437437:ℝ)/327811059,(457602910:ℝ)/648210189,(166109:ℝ)/235305,(26236216:ℝ)/37169127,(1855249177:ℝ)/2628546534,(11491:ℝ)/16281,(20999431:ℝ)/29755593,(823217243:ℝ)/1166552625,(212461:ℝ)/301077,(50386495:ℝ)/71407908,(5687290715:ℝ)/8060518197,(121559:ℝ)/172287,(195129733:ℝ)/276578775,(1007555665:ℝ)/1428194376,(88171:ℝ)/124983,(86279903:ℝ)/122309994,(14360714619:ℝ)/20358645905,(49765:ℝ)/70551,(325710163:ℝ)/461779821,(1229191147:ℝ)/1742776383,(322265:ℝ)/456921,(280422373:ℝ)/397615104,(5114880271:ℝ)/7252749075,(179881:ℝ)/255069,(691149949:ℝ)/980087859,(12769581299:ℝ)/18108597234,(385717:ℝ)/546993,(3492101:ℝ)/4952430,(134248283377:ℝ)/190394562405] u
def allFiniteValue (L:ℕ):ℝ:= if h:L<72 then
    if h0:0<L then smallValue ⟨L-1,by omega⟩ else 0
  else largeValue L

theorem small_optimum (u:Fin 71):threeOpt (u.val+1)=smallValue u:=by
  fin_cases u
  · exact optimum_one
  · exact Small2.optimum
  · exact Small3.optimum
  · exact Small4.optimum
  · exact Small5.optimum
  · exact Small6.optimum
  · exact Small7.optimum
  · exact Small8.optimum
  · exact Small9.optimum
  · exact Small10.optimum
  · exact Small11.optimum
  · exact Small12.optimum
  · exact Small13.optimum
  · exact Small14.optimum
  · exact Small15.optimum
  · exact Small16.optimum
  · exact Small17.optimum
  · exact Small18.optimum
  · exact Small19.optimum
  · exact Small20.optimum
  · exact Small21.optimum
  · exact Small22.optimum
  · exact Small23.optimum
  · exact Small24.optimum
  · exact Small25.optimum
  · exact Small26.optimum
  · exact Small27.optimum
  · exact Small28.optimum
  · exact Small29.optimum
  · exact Small30.optimum
  · exact Small31.optimum
  · exact Small32.optimum
  · exact Small33.optimum
  · exact Small34.optimum
  · exact Small35.optimum
  · exact Small36.optimum
  · exact Small37.optimum
  · exact Small38.optimum
  · exact Small39.optimum
  · exact Small40.optimum
  · exact Small41.optimum
  · exact Small42.optimum
  · exact Small43.optimum
  · exact Small44.optimum
  · exact Small45.optimum
  · exact Small46.optimum
  · exact Small47.optimum
  · exact Small48.optimum
  · exact Small49.optimum
  · exact Small50.optimum
  · exact Small51.optimum
  · exact Small52.optimum
  · exact Small53.optimum
  · exact Small54.optimum
  · exact Small55.optimum
  · exact Small56.optimum
  · exact Small57.optimum
  · exact Small58.optimum
  · exact Small59.optimum
  · exact Small60.optimum
  · exact Small61.optimum
  · exact Small62.optimum
  · exact Small63.optimum
  · exact Small64.optimum
  · exact Small65.optimum
  · exact Small66.optimum
  · exact Small67.optimum
  · exact Small68.optimum
  · exact Small69.optimum
  · exact Small70.optimum
  · exact Small71.optimum

theorem all_positive_sizes (L:ℕ)(hL:0<L):threeOpt L=allFiniteValue L:=by
  by_cases H:L<72
  · have E:=small_optimum (⟨L-1,by omega⟩:Fin 71)
    have S:L-1+1=L:=by omega
    change threeOpt (L-1+1)=_ at E
    rw [S] at E
    simpa [allFiniteValue,H,hL] using E
  · have E:=exact_threshold72 L (by omega)
    simpa [allFiniteValue,H] using E
#print axioms all_positive_sizes
end
end MathProofs.CorrelationGapBlockGridReduction
