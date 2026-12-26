import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockGridData08
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability08
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def LP:ZP:=[92,21]
def mP:ZP:=[30,7]
def jP:ZP:=[78,18]
def p:PCoeff:=⟨[5909001191808,9478225963344,6515744738724,2488452924888,570225946878,78400125342,5988458952,196036848],[-150556988464,-206975824064,-118556745654,-36218538720,-6223826385,-570403512,-21781872],[958981576,1098470388,503292468,115296657,13206186,605052],[2561465868,2934613068,1344821973,308134659,35300286,1617588],[69021834,63286245,21759255,3324888,190512]⟩
def AP:Fin 4→Fin 4→ZP:=![
  pFeature (const 0) (const 0) jP,pFeature LP LP LP,pFeature mP mP (inc mP 1),pFeature mP (inc mP 1) (inc mP 1)]
def win0:ZP:=[0]
def win1:ZP:=[0]
def win2:ZP:=[79,18]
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability08
