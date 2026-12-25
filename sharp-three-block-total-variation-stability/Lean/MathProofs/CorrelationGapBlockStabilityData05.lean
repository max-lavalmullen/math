import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockGridData05
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability05
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def LP:ZP:=[89,21]
def mP:ZP:=[29,7]
def jP:ZP:=[76,18]
def p:PCoeff:=⟨[4752124951108,7863466836590,5576554499604,2197089915804,519377915112,73666988766,5804868888,196036848],[-125181164175,-177464877816,-104827711852,-33024789700,-5852320537,-553116312,-21781872],[824384267,973270339,459617599,108524857,12812422,605052],[2201752918,2599981759,1228078186,290031931,34247570,1617588],[61334402,57921619,20511327,3228120,190512]⟩
def AP:Fin 4→Fin 4→ZP:=![
  pFeature (const 0) (const 0) jP,pFeature LP LP LP,pFeature mP mP (inc mP 1),pFeature mP (inc mP 1) (inc mP 1)]
def win0:ZP:=[30,7]
def win1:ZP:=[30,7]
def win2:ZP:=[30,7]
def winSign:Fin 4→Bool:=![false,true,false,true]
def winFeature:Fin 4→ZP:=pFeature win0 win1 win2
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR p win0 win1 win2
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
theorem winner_cost_positive:positive Pstar=true:=by decide
theorem winner_num_positive:positive Bpoly=true:=by decide
theorem winner_signs:∀i:Fin 4,nonneg (scale (pSign (winSign i)) (pCramer AP winFeature i))=true:=by
  intro i;fin_cases i <;> decide
theorem all_sign_checks (u:Fin 16):polynomialCheck (pComparison p AP Bpoly Pstar (maskSign u)) LP mP jP 2:=by
  fin_cases u <;> decide
#print axioms winner_signs
#print axioms all_sign_checks
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability05
