import MathProofs.CorrelationGapBlockExceptionDistanceRange
import MathProofs.CorrelationGapBlockExceptionEquality
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def nextCert:IntCert:=⟨40824,![-20412,20412,3132,-20412,20412],![114012,-12560,320,510,715],1020⟩
def nextStart:ℝ:=64/143
def nextEnd:ℝ:=219584/490303
def nextLine (G:ℝ):ℝ:=584/5103+715/40824*G
theorem nextCert_checked:checkGrid nextCert=true:=by decide
theorem nextCert_vector:certVector nextCert=certVector cert047:=by
  funext i;fin_cases i <;> norm_num [nextCert,cert047,certVector]
theorem nextCert_cap (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    ∑x,gridProb q x*exScore nextCert x≤(5692:ℝ)+715*(15552*(threeOpt 12-expect q coverage)):=by
  have M:=gridProb_moments (by decide:0<12) q hq
  have G:=gridCost_gap (by decide:0<12) coeff (by norm_num [coeff,integerCoeff]) q hq
  rw [←exact_at_12] at G
  have C:∑x,gridProb q x*exScore nextCert x≤
      ∑x,gridProb q x*((nextCert.y 0:ℝ)+(nextCert.y 1:ℝ)*tripleS (toTriple x)+
      (nextCert.y 2:ℝ)*tripleD (toTriple x)+(nextCert.y 3:ℝ)*tripleC (toTriple x)+
      (nextCert.y 4:ℝ)*(9*12^3*gridCost coeff x)):=by
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (exScore_bound nextCert nextCert_checked x) (gridProb_nonneg q hq x)
  have E:∑x,gridProb q x*((nextCert.y 0:ℝ)+(nextCert.y 1:ℝ)*tripleS (toTriple x)+
      (nextCert.y 2:ℝ)*tripleD (toTriple x)+(nextCert.y 3:ℝ)*tripleC (toTriple x)+
      (nextCert.y 4:ℝ)*(9*12^3*gridCost coeff x)) =
      (nextCert.y 0:ℝ)+12*(nextCert.y 1:ℝ)+56*(nextCert.y 2:ℝ)+48*(nextCert.y 3:ℝ)+
       (nextCert.y 4:ℝ)*9*12^3*(threeOpt 12-expect q coverage):=by
    simp_rw [mul_add,sum_add_distrib]
    simp_rw [←mul_assoc,mul_comm (gridProb q _)]
    simp_rw [mul_assoc,←mul_sum]
    have F:∑i,gridProb q i*(9*(12^3*gridCost coeff i))=(9*12^3)*(∑i,gridProb q i*gridCost coeff i):=by
      rw [mul_sum];apply sum_congr rfl;intro i _;ring
    rw [M.1,M.2.1,M.2.2.1,M.2.2.2,F,G]
    norm_num
    <;> ring
  rw [E] at C
  have E0:nextCert.y 0=114012:=by decide
  have E1:nextCert.y 1= -12560:=by decide
  have E2:nextCert.y 2=320:=by decide
  have E3:nextCert.y 3=510:=by decide
  have E4:nextCert.y 4=715:=by decide
  rw [E0,E1,E2,E3,E4] at C
  norm_num at C ⊢
  linarith only [C]

theorem nextCert_dot (p:SortedGrid 12→ℝ):
    (2:ℝ)/40824*(∑x,p x*exScore nextCert x)=
      exOff p+exDot (certVector cert047) (fun i=>p (exGrid i)):=by
  rw [score_decomp,←nextCert_vector]
  have H:((nextCert.scale/2:ℤ):ℝ)=20412:=by norm_num [nextCert]
  rw [H]
  unfold exDot certVector
  rw [mul_add,mul_sum]
  have C:(2:ℝ)/40824*(20412*exOff p)=exOff p:=by ring
  rw [C]
  congr 1
  apply sum_congr rfl
  intro i _
  norm_num [nextCert]
  ring

theorem next_exception_upper (G:ℝ)(hG:nextStart≤G)(hG':G≤nextEnd)
    (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))
    (Eq:15552*(threeOpt 12-expect q coverage)=G):
    ∃q':Law (Ground 3 12),IsPI q' (fun _=>1/3)∧expect q' coverage=threeOpt 12∧
      tvDistance (gridProb q) (gridProb q')≤nextLine G:=by
  let D:=2*nextLine G-exOff (gridProb q)
  have B:∀i:Fin 243,
    exDot (certVector (certs i)) (fun j=>gridProb q (exGrid j))≤
      max (exDot (certVector (certs i)) (exceptionWeights (1/81)))
        (exDot (certVector (certs i)) (exceptionWeights (2/153)))+D:=by
    intro i
    by_cases H:i=47
    · subst i
      rw [show certs (47:Fin 243)=cert047 by rfl,cert047_segment,cert047_segment,max_self]
      have E:=nextCert_cap q hq
      rw [Eq] at E
      have F:=nextCert_dot (gridProb q)
      norm_num [cert047,D,nextLine] at *
      linarith only [E,F]
    · have R:((certs i).y 4:ℝ)*9*12^3*47≤((certs i).scale:ℝ)*199584:=by
        exact_mod_cast second_checked i H
      have R':((certs i).y 4:ℝ)*9*12^3≤((certs i).scale:ℝ)*(199584/47):=by linarith
      have E:=cert_dot_slack (certs i) (certs_meta i) q hq (199584/47) (fun _=>0) R'
        (by intro x;simpa using exScore_bound (certs i) (certs_grid i) x)
      simp only [mul_zero,sum_const_zero,sub_zero] at E
      have X: (199584/47)*(threeOpt 12-expect q coverage)≤nextLine G:=by
        norm_num [nextLine,nextStart,nextEnd] at hG hG' ⊢
        linarith only [hG',Eq]
      dsimp [D]
      linarith only [E,X]
  obtain ⟨t,ht,ht',T⟩:=segment_bound_general actualCertSystem (fun j=>gridProb q (exGrid j)) D B
  obtain ⟨q',h',E,F⟩:=every_exception_mass_attained t ht ht'
  refine ⟨q',h',E,?_⟩
  rw [exLaw_eq q' t F]
  have V:=ex_tv (gridProb q) (gridProb_nonneg q hq) t
  dsimp [D] at T
  linarith only [V,T]

def nextTypes:Fin 5→Triple:=![(0,0,10),(3,3,4),(4,4,4),(4,4,5),(12,12,12)]
def nextGrid (i:Fin 5):SortedGrid 12:=tripleToGrid (nextTypes i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
def nextWeights (r:ℝ):Fin 5→ℝ:=![34/429-r*25/59616,32/429+r*49/3726,5/6-r*143/3456,r*143/4968,1/78-r*11/79488]
def nextMass (r:ℝ)(x:SortedGrid 12):ℝ:=∑i,nextWeights r i*pointMass (nextGrid i) x
theorem nextMass_weighted_sum (r:ℝ)(f:SortedGrid 12→ℝ):
    ∑x,nextMass r x*f x=∑i,nextWeights r i*f (nextGrid i):=by
  unfold nextMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_assoc,←mul_sum,pointMass_sum_mul]
theorem nextMass_moments (r:ℝ):GridMoments (nextMass r):=by
  intro i
  rw [nextMass_weighted_sum]
  fin_cases i <;> norm_num [gridFeature,momentVector,nextGrid,toTriple_tripleToGrid,nextTypes,nextWeights,
      tripleS,tripleD,tripleC,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring
theorem nextMass_realizable (r:ℝ)(hr:0≤r)(hr':r≤1920/6373939):
    ∃q:Law (Ground 3 12),IsPI q (fun _=>1/3)∧gridProb q=nextMass r:=by
  have H:∀i,0≤nextWeights r i:=by intro i;fin_cases i <;> norm_num [nextWeights] <;> linarith
  have N:∀x,0≤nextMass r x:=by
    intro x;unfold nextMass
    exact sum_nonneg (fun i _=>mul_nonneg (H i) (by unfold pointMass;split_ifs <;> norm_num))
  exact gridMoments_realize (by decide:1<12) _ N (nextMass_moments r)
theorem nextMass_gap (r:ℝ)(q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))(E:gridProb q=nextMass r):
    15552*(threeOpt 12-expect q coverage)=nextStart+r:=by
  have H:=gridCost_gap (by decide:0<12) coeff (by norm_num [coeff,integerCoeff]) q hq
  rw [←exact_at_12,E,nextMass_weighted_sum] at H
  norm_num [nextGrid,toTriple_tripleToGrid,nextTypes,nextWeights,gridCost,coeff,integerCoeff,Coeff.R,poly,Fin.sum_univ_succ] at H
  norm_num [nextStart]
  linarith only [H]
theorem nextMass_score (r:ℝ):
    ∑x,nextMass r x*exScore nextCert x=5692+715*(nextStart+r):=by
  rw [nextMass_weighted_sum]
  norm_num [nextGrid,toTriple_tripleToGrid,nextTypes,nextWeights,exScore,intScore,nextCert,nextStart,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;>
    rw [show (![(-20412:ℤ),20412,3132,-20412,20412]:Fin 5→ℤ) 4=20412 by decide] <;> norm_num <;> ring
theorem next_exception_witness (G:ℝ)(hG:nextStart≤G)(hG':G≤nextEnd):
    ∃q:Law (Ground 3 12),IsPI q (fun _=>1/3)∧15552*(threeOpt 12-expect q coverage)=G∧
    ∀q':Law (Ground 3 12),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt 12→
      nextLine G≤tvDistance (gridProb q) (gridProb q'):=by
  let r:=G-nextStart
  have hr:0≤r:=sub_nonneg.mpr hG
  have hr':r≤1920/6373939:=by unfold r;norm_num [nextStart,nextEnd] at hG' ⊢;linarith
  obtain ⟨q,hq,E⟩:=nextMass_realizable r hr hr'
  have gap:=nextMass_gap r q hq E
  have H:15552*(threeOpt 12-expect q coverage)=G:=by dsimp [r] at gap;linarith
  refine ⟨q,hq,H,?_⟩
  intro q' hq' O
  let t:=countTypeMass q' (12,12,12)
  have F:=exceptional_law q' hq' O
  rw [exLaw_eq q' _ F]
  have T:=ex_tv (gridProb q) (gridProb_nonneg q hq) t
  have S:=nextCert_dot (gridProb q)
  have ES:∑x,gridProb q x*exScore nextCert x=5692+715*(nextStart+r):=by rw [E,nextMass_score]
  rw [ES] at S
  have A:∑i,witnessSign i*(gridProb q (exGrid i)-exceptionWeights t i)≤
      ∑i,|gridProb q (exGrid i)-exceptionWeights t i|:=by
    apply sum_le_sum
    intro i _
    calc
      _ ≤ |witnessSign i*(gridProb q (exGrid i)-exceptionWeights t i)|:=le_abs_self _
      _ = |witnessSign i| * |gridProb q (exGrid i)-exceptionWeights t i|:=abs_mul _ _
      _ ≤ _ :=by simpa using (mul_le_mul_of_nonneg_right (witnessSign_bound i)
        (abs_nonneg (gridProb q (exGrid i)-exceptionWeights t i)))
  have P:=cert047_segment t
  rw [cert047_vector] at P S
  unfold exDot at P S
  simp_rw [mul_sub,sum_sub_distrib] at A
  change nextLine G≤tvDistance (gridProb q) (exMass t)
  norm_num [cert047,nextLine,r] at P S ⊢
  linarith only [A,P,S,T]

#print axioms next_exception_upper
#print axioms next_exception_witness
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
