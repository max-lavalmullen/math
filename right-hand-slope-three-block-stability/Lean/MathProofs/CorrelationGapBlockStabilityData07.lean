import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockGridData07
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability07
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def LP:ZP:=[91,21]
def mP:ZP:=[30,7]
def jP:ZP:=[78,18]
def p:PCoeff:=⟨[5668677869400,9147452670720,6326054923734,2430437082570,560245224294,77484397662,5953452372,196036848],[-145345147740,-200995955316,-115812380919,-35588812560,-6151579119,-567088074,-21781872],[931663980,1073361612,494638305,113971011,13130040,605052],[2490537036,2869454817,1322376402,304698345,35103012,1617588],[67687308,62365041,21547305,3308634,190512]⟩
def AP:Fin 4→Fin 4→ZP:=![
  pFeature (const 0) (const 0) jP,pFeature LP LP LP,pFeature mP mP mP,pFeature mP mP (inc mP 1)]
def win0:ZP:=[30,7]
def win1:ZP:=[31,7]
def win2:ZP:=[31,7]
def winSign:Fin 4→Bool:=![false,true,false,true]
def winFeature:Fin 4→ZP:=pFeature win0 win1 win2
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR p win0 win1 win2
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
theorem winner_cost_positive:positive Pstar=true:=by decide
theorem winner_num_positive:positive Bpoly=true:=by decide
theorem winner_signs:∀i:Fin 4,nonneg (scale (pSign (winSign i)) (pCramer AP winFeature i))=true:=by
  intro i;fin_cases i <;> decide
theorem all_sign_checks (u:Fin 16):polynomialCheck (pComparison p AP Bpoly Pstar (maskSign u)) LP mP jP 1:=by
  fin_cases u <;> decide
#print axioms winner_signs
#print axioms all_sign_checks
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability07
