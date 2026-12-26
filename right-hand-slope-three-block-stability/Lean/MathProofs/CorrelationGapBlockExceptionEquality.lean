import MathProofs.CorrelationGapBlockExceptionRigid
namespace MathProofs.CorrelationGapBlockGridReduction.Small12
open Finset hiding expect
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000
theorem c47_y0:cert047.y 0=-68598:=rfl
theorem c47_y1:cert047.y 1=7640:=rfl
theorem c47_y2:cert047.y 2=-44:=rfl
theorem c47_y3:cert047.y 3=-426:=rfl
theorem c47_y4:cert047.y 4=1859:=rfl
theorem c47_f0:cert047.f 0=-3402:=rfl
theorem c47_f1:cert047.f 1=3402:=rfl
theorem c47_f2:cert047.f 2=522:=rfl
theorem c47_f3:cert047.f 3=-3402:=rfl
theorem c47_f4:cert047.f 4=3402:=rfl
theorem score_eq_tight (x:SortedGrid 12)(hx:toTriple x∈tightTypes):
    exScore cert047 x=(cert047.y 0:ℝ)+(cert047.y 1:ℝ)*tripleS (toTriple x)+
      (cert047.y 2:ℝ)*tripleD (toTriple x)+(cert047.y 3:ℝ)*tripleC (toTriple x)+
      (cert047.y 4:ℝ)*(9*12^3*gridCost coeff x):=by
  simp only [tightTypes,List.mem_cons,List.not_mem_nil,or_false] at hx
  unfold exScore gridCost
  rw [c47_y0,c47_y1,c47_y2,c47_y3,c47_y4]
  rcases hx with H|H|H|H|H|H <;> rw [H] <;>
    norm_num [intScore,tripleS,tripleD,tripleC,coeff,integerCoeff,Coeff.R,poly,c47_y0,c47_y1,c47_y2,c47_y3,c47_y4,c47_f0,c47_f1,c47_f2,c47_f3,c47_f4] <;> norm_num [cert047]
theorem supported_score_eq (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))
    (H:∀x,toTriple x∉tightTypes→gridProb q x=0):
    ∑x,gridProb q x*exScore cert047 x=(cert047.top:ℝ)+(cert047.scale:ℝ)*(29744/7)*(threeOpt 12-expect q coverage):=by
  have M:=gridProb_moments (by decide:0<12) q hq
  have G:=gridCost_gap (by decide:0<12) coeff (by norm_num [coeff,integerCoeff]) q hq
  rw [←exact_at_12] at G
  have C:∑x,gridProb q x*exScore cert047 x=
      ∑x,gridProb q x*((cert047.y 0:ℝ)+(cert047.y 1:ℝ)*tripleS (toTriple x)+
      (cert047.y 2:ℝ)*tripleD (toTriple x)+(cert047.y 3:ℝ)*tripleC (toTriple x)+
      (cert047.y 4:ℝ)*(9*12^3*gridCost coeff x)):=by
    apply sum_congr rfl
    intro x _
    by_cases h:toTriple x∈tightTypes
    · rw [score_eq_tight x h]
    · rw [H x h,zero_mul,zero_mul]
  have E:∑x,gridProb q x*((cert047.y 0:ℝ)+(cert047.y 1:ℝ)*tripleS (toTriple x)+
      (cert047.y 2:ℝ)*tripleD (toTriple x)+(cert047.y 3:ℝ)*tripleC (toTriple x)+
      (cert047.y 4:ℝ)*(9*12^3*gridCost coeff x)) =
      (cert047.y 0:ℝ)+12*(cert047.y 1:ℝ)+56*(cert047.y 2:ℝ)+48*(cert047.y 3:ℝ)+
       (cert047.y 4:ℝ)*9*12^3*(threeOpt 12-expect q coverage):=by
    simp_rw [mul_add,sum_add_distrib]
    simp_rw [←mul_assoc,mul_comm (gridProb q _)]
    simp_rw [mul_assoc,←mul_sum]
    have F:∑i,gridProb q i*(9*(12^3*gridCost coeff i))=(9*12^3)*(∑i,gridProb q i*gridCost coeff i):=by
      rw [mul_sum];apply sum_congr rfl;intro i _;ring
    rw [M.1,M.2.1,M.2.2.1,M.2.2.2,F,G]
    norm_num
    <;> ring
  rw [C,E]
  rw [c47_y0,c47_y1,c47_y2,c47_y3,c47_y4]
  norm_num [cert047]
  <;> ring

theorem cert047_vector:certVector cert047=witnessSign:=by
  funext i
  fin_cases i <;> norm_num [certVector,cert047,witnessSign]
theorem cert047_segment (t:ℝ):exDot (certVector cert047) (exceptionWeights t)=
    2*(cert047.top:ℝ)/(cert047.scale:ℝ):=by
  rw [cert047_vector]
  norm_num [exDot,witnessSign,exceptionWeights,cert047,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring
theorem exceptional_equality_converse (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3))
    (H:∀x,toTriple x∉tightTypes→gridProb q x=0)
    (q':Law (Ground 3 12))(hq':IsPI q' (fun _=>1/3))(O:expect q' coverage=threeOpt 12):
    (29744/7)*(threeOpt 12-expect q coverage)≤tvDistance (gridProb q) (gridProb q'):=by
  let t:=countTypeMass q' (12,12,12)
  have F:=exceptional_law q' hq' O
  rw [exLaw_eq q' _ F]
  have T:=ex_tv (gridProb q) (gridProb_nonneg q hq) t
  have E:=supported_score_eq q hq H
  rw [score_decomp,meta_half cert047 cert047_meta] at E
  have D:exDot (certVector cert047) (fun i=>gridProb q (exGrid i))=
       2/(cert047.scale:ℝ)*(∑i,gridProb q (exGrid i)*(cert047.f i:ℝ)):=by
    unfold exDot certVector
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have A:∑i,witnessSign i*(gridProb q (exGrid i)-exceptionWeights t i)≤
      ∑i,|gridProb q (exGrid i)-exceptionWeights t i|:=by
    apply sum_le_sum
    intro i _
    calc
      _ ≤ |witnessSign i*(gridProb q (exGrid i)-exceptionWeights t i)|:=le_abs_self _
      _ = |witnessSign i| * |gridProb q (exGrid i)-exceptionWeights t i|:=abs_mul _ _
      _ ≤ _ :=by simpa using (mul_le_mul_of_nonneg_right (witnessSign_bound i)
        (abs_nonneg (gridProb q (exGrid i)-exceptionWeights t i)))
  have S:=cert047_segment t
  rw [cert047_vector] at D S
  unfold exDot at D S
  simp_rw [mul_sub,sum_sub_distrib] at A
  norm_num [cert047] at E D S
  linarith only [A,E,D,S,T]
theorem exceptional_sharp_iff (q:Law (Ground 3 12))(hq:IsPI q (fun _=>1/3)):
    (∀q':Law (Ground 3 12),IsPI q' (fun _=>1/3)→expect q' coverage=threeOpt 12→
      (29744/7)*(threeOpt 12-expect q coverage)≤tvDistance (gridProb q) (gridProb q'))↔
      (∀x,toTriple x∉tightTypes→gridProb q x=0):=by
  constructor
  · exact exceptional_equality_support q hq
  · exact exceptional_equality_converse q hq
#print axioms exceptional_sharp_iff
end
end MathProofs.CorrelationGapBlockGridReduction.Small12
