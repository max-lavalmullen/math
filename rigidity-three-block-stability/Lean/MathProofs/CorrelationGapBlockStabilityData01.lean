import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockGridData01
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability01
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def LP:ZP:=[85,21]
def mP:ZP:=[28,7]
def jP:ZP:=[73,18]
def p:PCoeff:=⟨[3532107791520,6098291297952,4512266628450,1854803661501,457447693143,67690106064,5564490372,196036848],[-96956990424,-143441533662,-88419784362,-29067832360,-5375121199,-530093466,-21781872],[665369208,819961758,404182044,99614599,12275284,605052],[1778653764,2192017785,1080545622,266316743,32817848,1617588],[51752124,50993331,18841353,3093930,190512]⟩
def AP:Fin 4→Fin 4→ZP:=![
  pFeature (const 0) (const 0) jP,pFeature LP LP LP,pFeature mP mP mP,pFeature mP mP (inc mP 1)]
def win0:ZP:=[28,7]
def win1:ZP:=[29,7]
def win2:ZP:=[29,7]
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability01
