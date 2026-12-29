import MathProofs.CorrelationGapBlockEndpointFloorData00
import MathProofs.CorrelationGapBlockEndpointFloorData01
import MathProofs.CorrelationGapBlockEndpointFloorData02
import MathProofs.CorrelationGapBlockEndpointFloorData03
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints
open Finset
set_option maxHeartbeats 0
def cert:Fin 11→Cert:=![c00,c01,c02,c03,c04,c05,c06,c07,c08,c09,c10]
def q:Fin 11→Fin 20→ℚ:=![p00,p01,p02,p03,p04,p05,p06,p07,p08,p09,p10]
theorem all_dual(k:Fin 11):dualOK (cert k):=by
  fin_cases k
  · exact dual00
  · exact dual01
  · exact dual02
  · exact dual03
  · exact dual04
  · exact dual05
  · exact dual06
  · exact dual07
  · exact dual08
  · exact dual09
  · exact dual10
theorem all_point(k:Fin 11):pointOK (cert k) (cert k).lo (q k):=by
  fin_cases k
  · exact point00
  · exact point01
  · exact point02
  · exact point03
  · exact point04
  · exact point05
  · exact point06
  · exact point07
  · exact point08
  · exact point09
  · exact point10
theorem all_rank(k:Fin 11):rankOK (cert k):=by
  fin_cases k
  · exact rank00
  · exact rank01
  · exact rank02
  · exact rank03
  · exact rank04
  · exact rank05
  · exact rank06
  · exact rank07
  · exact rank08
  · exact rank09
  · exact rank10
theorem all_radius_pos(k:Fin 11):0<(cert k).m*(cert k).lo+(cert k).b:=by revert k;decide +kernel
theorem all_radius_max(k:Fin 11):(cert k).m*(cert k).lo+(cert k).b≤1/4:=by revert k;decide +kernel
theorem radius_max_iff(k:Fin 11):((cert k).m*(cert k).lo+(cert k).b=1/4)↔k=4:=by revert k;decide +kernel
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Endpoints
