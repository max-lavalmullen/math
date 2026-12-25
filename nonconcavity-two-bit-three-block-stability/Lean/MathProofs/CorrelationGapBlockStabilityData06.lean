import MathProofs.CorrelationGapBlockCertificateCompare
import MathProofs.CorrelationGapBlockGridData06
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability06
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def LP:ZP:=[90,21]
def mP:ZP:=[30,7]
def jP:ZP:=[76,18]
def p:PCoeff:=⟨[4953117600000,8148470400000,5744937960000,2250146304000,528781402800,74555841024,5839875468,196036848],[-129687480000,-182787948000,-107342776800,-33618935280,-5922497308,-556431750,-21781872],[848880000,996408000,467812800,109814880,12888568,605052],[2265192000,2659910400,1249306560,293373808,34444844,1617588],[62564400,58794120,20717604,3244374,190512]⟩
def AP:Fin 4→Fin 4→ZP:=![
  pFeature (const 0) (const 0) jP,pFeature LP LP LP,pFeature (dec mP 1) mP mP,pFeature mP mP mP]
def win0:ZP:=[0]
def win1:ZP:=[0]
def win2:ZP:=[77,18]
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability06
