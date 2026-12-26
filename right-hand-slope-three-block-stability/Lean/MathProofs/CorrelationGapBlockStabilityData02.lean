import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockGridData02
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability02
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def LP:ZP:=[86,21]
def mP:ZP:=[28,7]
def jP:ZP:=[73,18]
def p:PCoeff:=⟨[3692890361600,6334921531784,4657370507862,1902257928165,466177059411,68546507778,5599496952,196036848],[-100688563984,-148018900872,-90665669257,-29618788794,-5442699157,-533408904,-21781872],[686315408,840535840,411760027,100855083,12351430,605052],[1832984432,2245368768,1100190541,269531549,33015122,1617588],[52846708,51800521,19039755,3110184,190512]⟩
def AP:Fin 4→Fin 4→ZP:=![
  pFeature (const 0) (const 0) jP,pFeature LP LP LP,pFeature mP mP (inc mP 1),pFeature mP (inc mP 1) (inc mP 1)]
def win0:ZP:=[0]
def win1:ZP:=[0]
def win2:ZP:=[74,18]
def winSign:Fin 4→Bool:=![true,false,false,true]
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability02
