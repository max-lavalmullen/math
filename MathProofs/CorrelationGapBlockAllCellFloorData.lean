import MathProofs.CorrelationGapBlockAllCellFloorData00
import MathProofs.CorrelationGapBlockAllCellFloorData01
import MathProofs.CorrelationGapBlockAllCellFloorData02
import MathProofs.CorrelationGapBlockAllCellFloorData03
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.AllCells
open Finset
set_option maxHeartbeats 0
def cert:Fin 16→Cert:=![c00,c01,c02,c03,c04,c05,c06,c07,c08,c09,c10,c11,c12,c13,c14,c15]
def segment:Fin 16→Fin 9:=![0,0,0,1,2,3,4,4,5,5,5,6,6,6,7,8]
theorem all_dual(k:Fin 16):dualOK (cert k):=by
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
  · exact dual11
  · exact dual12
  · exact dual13
  · exact dual14
  · exact dual15
theorem all_witness(k:Fin 16):witnessOK (cert k):=by
  fin_cases k
  · exact witness00
  · exact witness01
  · exact witness02
  · exact witness03
  · exact witness04
  · exact witness05
  · exact witness06
  · exact witness07
  · exact witness08
  · exact witness09
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
theorem all_rank(k:Fin 16)(hk:k≠0):rankOK (cert k):=by
  fin_cases k
  · exact False.elim (hk rfl)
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
  · exact rank11
  · exact rank12
  · exact rank13
  · exact rank14
  · exact rank15
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.AllCells
