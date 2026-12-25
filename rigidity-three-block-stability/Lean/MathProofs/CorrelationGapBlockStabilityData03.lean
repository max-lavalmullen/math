import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockGridData03
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability03
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def LP:ZP:=[87,21]
def mP:ZP:=[29,7]
def jP:ZP:=[74,18]
def p:PCoeff:=⟨[3961523317860,6728313228768,4897408853556,1980373142160,480476335500,69942529440,5656285404,196036848],[-107338379122,-156127207838,-94620361668,-30583211036,-5560295482,-539144550,-21781872],[727084868,880247788,426265896,103210072,12494804,605052],[1939998616,2349656444,1138301736,275721488,33392128,1617588],[55440402,53694834,19500918,3147606,190512]⟩
def AP:Fin 4→Fin 4→ZP:=![
  pFeature (const 0) (const 0) jP,pFeature LP LP LP,pFeature (dec mP 1) mP mP,pFeature mP mP mP]
def win0:ZP:=[28,7]
def win1:ZP:=[28,7]
def win2:ZP:=[29,7]
def winSign:Fin 4→Bool:=![false,true,true,false]
def winFeature:Fin 4→ZP:=pFeature win0 win1 win2
def Bpoly:ZP:=pNormNum AP winFeature winSign
def Pstar:ZP:=pR p win0 win1 win2
def maskSign (u:Fin 16)(i:Fin 4):Bool:=Nat.testBit u.val i.val
theorem winner_cost_positive:positive Pstar=true:=by decide
theorem winner_num_positive:positive Bpoly=true:=by decide
theorem winner_signs:∀i:Fin 4,nonneg (scale (pSign (winSign i)) (pCramer AP winFeature i))=true:=by
  intro i;fin_cases i <;> decide
theorem all_sign_checks (u:Fin 16):polynomialCheck (pComparison p AP Bpoly Pstar (maskSign u)) LP mP jP 0:=by
  fin_cases u <;> decide
#print axioms winner_signs
#print axioms all_sign_checks
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability03
