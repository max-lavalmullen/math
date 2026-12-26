import MathProofs.CorrelationGapBlockExceptionScoreSlack
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

def tightTypes:List Triple:=[(0,0,9),(0,0,10),(3,3,4),(3,4,4),(4,4,4),(12,12,12)]
def badInt (v:Triple):ℤ:=if v∈tightTypes then 0 else 1
def bad (x:SortedGrid 12):ℝ:=(badInt (toTriple x):ℤ)
def badMass (p:SortedGrid 12→ℝ):ℝ:=∑x,p x*bad x
theorem bad_nonneg (x:SortedGrid 12):0≤bad x:=by unfold bad badInt;split_ifs <;> norm_num
theorem badMass_nonneg (p:SortedGrid 12→ℝ)(pn:∀x,0≤p x):0≤badMass p:=by
  exact sum_nonneg (fun x _=>mul_nonneg (pn x) (bad_nonneg x))
def strictGridCheck:Bool:=gridList.all (fun v=>
  decide (intScore cert047 v.1.val v.2.1.val v.2.2.val+
    18*badInt (v.1.val,v.2.1.val,v.2.2.val)≤
    intBound cert047 v.1.val v.2.1.val v.2.2.val))
def residualBadCheck:Bool:=gridList.all (fun v=>
  decide (17*badInt (v.1.val,v.2.1.val,v.2.2.val)≤
    intResidual v.1.val v.2.1.val v.2.2.val))
theorem strict_checked:strictGridCheck=true:=by decide
theorem residual_checked:residualBadCheck=true:=by decide
theorem second_checked:∀i:Fin 243,i≠47→(certs i).y 4*9*12^3*47≤(certs i).scale*199584:=by
  decide
theorem best_residual_cap:(cert047.y 4:ℝ)*9*12^3≤(cert047.scale:ℝ)*(29744/7):=by
  change (1859:ℝ)*9*12^3≤6804*(29744/7)
  norm_num
theorem strict_pt (x:SortedGrid 12):
    exScore cert047 x+18*bad x≤(cert047.y 0:ℝ)+(cert047.y 1:ℝ)*tripleS (toTriple x)+
      (cert047.y 2:ℝ)*tripleD (toTriple x)+(cert047.y 3:ℝ)*tripleC (toTriple x)+
      (cert047.y 4:ℝ)*(9*12^3*gridCost coeff x):=by
  have H:=List.all_eq_true.mp strict_checked x.val (gridList_mem x.val.1 x.val.2.1 x.val.2.2 x.prop.1 x.prop.2)
  have A:=of_decide_eq_true H
  have B:((intScore cert047 (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2+
       18*badInt (toTriple x):ℤ):ℝ)≤
      ((intBound cert047 (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2:ℤ):ℝ):=by exact_mod_cast A
  unfold exScore bad
  push_cast at B
  convert B using 1
  norm_num [intBound,intSum,intSq,intCross,intResidual,tripleS,tripleD,tripleC,
    gridCost,coeff,integerCoeff,Coeff.R,poly]
  <;> ring
theorem bad_residual (x:SortedGrid 12):17*bad x≤9*12^3*gridCost coeff x:=by
  have H:=List.all_eq_true.mp residual_checked x.val (gridList_mem x.val.1 x.val.2.1 x.val.2.2 x.prop.1 x.prop.2)
  have A:=of_decide_eq_true H
  have B:((17*badInt (toTriple x):ℤ):ℝ)≤
      ((intResidual (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2:ℤ):ℝ):=by exact_mod_cast A
  unfold bad
  push_cast at B
  convert B using 1
  norm_num [intSum,intSq,intCross,intResidual,gridCost,coeff,integerCoeff,Coeff.R,poly]
  <;> ring
theorem bad_gap (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    17*badMass (gridProb q)≤15552*(threeOpt 12-expect q coverage):=by
  have A:∑x,gridProb q x*(17*bad x)≤∑x,gridProb q x*(9*12^3*gridCost coeff x):=
    sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (bad_residual x) (gridProb_nonneg q hq x))
  have L:∑x,gridProb q x*(17*bad x)=17*badMass (gridProb q):=by
    unfold badMass;rw [mul_sum];apply sum_congr rfl;intro x _;ring
  have R:∑x,gridProb q x*(9*12^3*gridCost coeff x)=(9*12^3)*(∑x,gridProb q x*gridCost coeff x):=by
    rw [mul_sum];apply sum_congr rfl;intro x _;ring
  rw [L,R,gridCost_gap (by decide:0<12) coeff (by norm_num [coeff,integerCoeff]) q hq,←exact_at_12] at A
  norm_num at A
  exact A

theorem stronger_cert_bound (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))(i:Fin 243):
    exDot (certVector (certs i)) (fun j=>gridProb q (exGrid j))≤
      max (exDot (certVector (certs i)) (exceptionWeights (1/81)))
        (exDot (certVector (certs i)) (exceptionWeights (2/153)))+
        (2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)-
          2*badMass (gridProb q)/400):=by
  have P:=badMass_nonneg (gridProb q) (gridProb_nonneg q hq)
  by_cases H:i=47
  · subst i
    rw [show certs (47:Fin 243)=cert047 by rfl]
    have E:=cert_dot_slack cert047 cert047_meta q hq (29744/7) (fun x=>18*bad x) best_residual_cap strict_pt
    have B:∑x,gridProb q x*(18*bad x)=18*badMass (gridProb q):=by
      unfold badMass;rw [mul_sum];apply sum_congr rfl;intro x _;ring
    rw [B] at E
    norm_num [cert047] at E ⊢
    linarith only [E,P]
  · have R:((certs i).y 4:ℝ)*9*12^3*47≤((certs i).scale:ℝ)*199584:=by
      exact_mod_cast second_checked i H
    have R':((certs i).y 4:ℝ)*9*12^3≤((certs i).scale:ℝ)*(199584/47):=by linarith
    have E:=cert_dot_slack (certs i) (certs_meta i) q hq (199584/47) (fun _=>0) R'
      (by intro x;simpa using exScore_bound (certs i) (certs_grid i) x)
    simp only [mul_zero,sum_const_zero,sub_zero] at E
    have B:=bad_gap q hq
    linarith only [E,B,P]
theorem exceptional_rigid_upper (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    ∃q':Law (Ground 3 12),IsPI q' (fun _=>1/3)∧expect q' coverage=threeOpt 12∧
      tvDistance (gridProb q) (gridProb q')≤(29744/7)*(threeOpt 12-expect q coverage)-
        badMass (gridProb q)/400:=by
  let D:=2*(29744/7)*(threeOpt 12-expect q coverage)-exOff (gridProb q)-2*badMass (gridProb q)/400
  obtain ⟨t,ht,ht',T⟩:=segment_bound_general actualCertSystem (fun j=>gridProb q (exGrid j)) D (stronger_cert_bound q hq)
  obtain ⟨q',h',E,F⟩:=every_exception_mass_attained t ht ht'
  refine ⟨q',h',E,?_⟩
  rw [exLaw_eq q' t F]
  have V:=ex_tv (gridProb q) (gridProb_nonneg q hq) t
  dsimp [D] at T
  linarith only [V,T]
theorem exceptional_equality_support (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))
    (Eq:∀q':Law (Ground 3 12),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt 12→
      (29744/7)*(threeOpt 12-expect q coverage)≤tvDistance (gridProb q) (gridProb q')):
    ∀x,toTriple x∉tightTypes→gridProb q x=0:=by
  obtain ⟨q',h',E,V⟩:=exceptional_rigid_upper q hq
  have H:=Eq q' h' E
  have N:=badMass_nonneg (gridProb q) (gridProb_nonneg q hq)
  have M:badMass (gridProb q)=0:=by linarith only [H,V,N]
  intro x hx
  have A:∀x∈(univ:Finset (SortedGrid 12)),0≤gridProb q x*bad x:=
    fun x _=>mul_nonneg (gridProb_nonneg q hq x) (bad_nonneg x)
  have B:∀x∈(univ:Finset (SortedGrid 12)),gridProb q x*bad x=0:=
    (sum_eq_zero_iff_of_nonneg A).mp M
  have C:=B x (mem_univ x)
  simp [bad,badInt,hx] at C
  exact C
#print axioms exceptional_rigid_upper
#print axioms exceptional_equality_support
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
