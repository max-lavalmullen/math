import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockGridData04
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability04
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def LP:ZP:=[88,21]
def mP:ZP:=[29,7]
def jP:ZP:=[75,18]
def p:PCoeff:=⟨[4433824830600,7410330055719,5307767048205,2112057253593,504246363831,72230910192,5748080436,196036848],[-117559564233,-168421657368,-100535707056,-32006274720,-5731471053,-547380666,-21781872],[779225331,930392535,444350571,106108863,12669048,605052],[2083114062,2487307986,1187950305,283680327,33870564,1617588],[58543812,55932615,20038779,3190698,190512]⟩
def AP:Fin 4→Fin 4→ZP:=![
  pFeature (const 0) (const 0) jP,pFeature LP LP LP,pFeature mP mP mP,pFeature mP mP (inc mP 1)]
def win0:ZP:=[0]
def win1:ZP:=[0]
def win2:ZP:=[76,18]
def winSign:Fin 4→Bool:=![true,false,false,true]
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability04
