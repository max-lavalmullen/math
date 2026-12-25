import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockGridData00
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability00
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def LP:ZP:=[84,21]
def mP:ZP:=[28,7]
def jP:ZP:=[71,18]
def p:PCoeff:=⟨[3057284192256,5388505984512,4070170282752,1707940785600,430004405880,64955054934,5450913468,196036848],[-85828105216,-129585465856,-81519059328,-27349426048,-5161160788,-519437142,-21781872],[602362880,757256192,380779392,95732672,12033812,605052],[1607105920,2021241376,1016791944,255738742,32159680,1617588],[47576256,47877312,18066300,3029670,190512]⟩
def AP:Fin 4→Fin 4→ZP:=![
  pFeature (const 0) (const 0) jP,pFeature LP LP LP,pFeature (dec mP 1) mP mP,pFeature mP mP mP]
def win0:ZP:=[0]
def win1:ZP:=[0]
def win2:ZP:=[72,18]
def winSign:Fin 4→Bool:=![true,false,false,true]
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability00
