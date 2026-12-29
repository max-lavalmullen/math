import MathProofs.CorrelationGapTwoSureAffineBernoulliCore
import MathProofs.CorrelationGapTwoSureAffineBetaWeights
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

variable {ι:Type*} [DecidableEq ι]

def subWeight (p:ℝ)(S T:Finset ι):ℝ:=p^T.card*(1-p)^(S.card-T.card)
def subAvg (p:ℝ)(S:Finset ι)(f:Finset ι→ℝ):ℝ:=
  ∑T∈S.powerset, subWeight p S T*f T

theorem subAvg_insert (p:ℝ)(S:Finset ι)(i:ι)(hi:i∉S)(f:Finset ι→ℝ):
    subAvg p (insert i S) f=(1-p)*subAvg p S f+p*subAvg p S (fun T=>f (insert i T)):=by
  unfold subAvg
  rw [sum_powerset_insert hi]
  have A:∀T∈S.powerset,subWeight p (insert i S) T*f T=(1-p)*(subWeight p S T*f T):=by
    intro T hT
    have leT:=card_le_card (mem_powerset.mp hT)
    unfold subWeight
    rw [card_insert_of_notMem hi,show S.card+1-T.card=S.card-T.card+1 by omega,pow_succ]
    ring
  have B:∀T∈S.powerset,subWeight p (insert i S) (insert i T)*f (insert i T)=p*(subWeight p S T*f (insert i T)):=by
    intro T hT
    have notT:i∉T:=fun ht=>hi (mem_powerset.mp hT ht)
    unfold subWeight
    rw [card_insert_of_notMem hi,card_insert_of_notMem notT,
      show S.card+1-(T.card+1)=S.card-T.card by omega,pow_succ]
    ring
  rw [sum_congr rfl A,sum_congr rfl B,←mul_sum,←mul_sum]

theorem bern_perm (p:ℝ)(as bs:List ℝ)(P:as.Perm bs)(f:ℝ→ℝ):
    bernAvg p as f=bernAvg p bs f:=by
  induction P generalizing f with
  | nil=>rfl
  | cons a P ih =>
    simp only [bernAvg,ih]
  | swap a b ts =>
    simp only [bernAvg]
    have E:(fun x:ℝ=>f (x+a+b))=(fun x=>f (x+b+a)):=by funext x;congr 1;ring
    rw [E]
    ring
  | trans P Q ihP ihQ=>exact (ihP f).trans (ihQ f)

theorem subAvg_sum (p:ℝ)(S:Finset ι)(a:ι→ℝ)(f:ℝ→ℝ):
    subAvg p S (fun T=>f (∑i∈T,a i))=bernAvg p (S.toList.map a) f:=by
  induction S using Finset.induction_on generalizing f with
  | empty=>simp [subAvg,subWeight,bernAvg]
  | @insert i S hi ih =>
    rw [subAvg_insert p S i hi]
    have P:((insert i S).toList.map a).Perm (a i::S.toList.map a):=
      (Finset.toList_insert hi).map a
    rw [bern_perm p _ _ P,bernAvg,ih f]
    have E:subAvg p S (fun T=>f (∑j∈insert i T,a j))=
        subAvg p S (fun T=>f ((∑j∈T,a j)+a i)):=by
      unfold subAvg
      apply sum_congr rfl
      intro T hT
      have notT:i∉T:=fun ht=>hi (mem_powerset.mp hT ht)
      change subWeight p S T*f (∑j∈insert i T,a j)=subWeight p S T*f ((∑j∈T,a j)+a i)
      rw [sum_insert notT,add_comm (a i)]
    rw [E,ih (fun x=>f (x+a i))]

def permWeight (S T:Finset ι):ℝ:=betaWeight T.card (S.card-T.card)
def outerWeight (S T:Finset ι):ℝ:=betaWeight (T.card+1) (S.card-T.card)

theorem subAvg_integral (S:Finset ι)(f:Finset ι→ℝ):
    (∫ p in (0:ℝ)..1,subAvg p S f)=∑T∈S.powerset,permWeight S T*f T:=by
  unfold subAvg
  rw [intervalIntegral.integral_finset_sum (fun T _=> ((by unfold subWeight;fun_prop :
    Continuous (fun p:ℝ=>subWeight p S T*f T))).intervalIntegrable 0 1)]
  apply sum_congr rfl
  intro T _
  rw [intervalIntegral.integral_mul_const]
  unfold subWeight permWeight
  rw [betaWeight_integral]

theorem subAvg_outer_integral (S:Finset ι)(f:Finset ι→ℝ):
    (∫ p in (0:ℝ)..1,2*p*subAvg p S f)=∑T∈S.powerset,2*outerWeight S T*f T:=by
  have E:(fun p:ℝ=>2*p*subAvg p S f)=(fun p=>∑T∈S.powerset,
      (2*p*subWeight p S T)*f T):=by
    funext p
    unfold subAvg
    rw [mul_sum]
    apply sum_congr rfl
    intro T _
    ring
  rw [E,intervalIntegral.integral_finset_sum (fun T _=> ((by unfold subWeight;fun_prop :
    Continuous (fun p:ℝ=>(2*p*subWeight p S T)*f T))).intervalIntegrable 0 1)]
  apply sum_congr rfl
  intro T _
  rw [intervalIntegral.integral_mul_const]
  unfold subWeight outerWeight
  rw [first_sure_weight]

theorem permWeight_total (S:Finset ι):∑T∈S.powerset,permWeight S T=1:=by
  have H (p:ℝ):subAvg p S (fun _=>1)=1:=by
    induction S using Finset.induction_on with
    | empty=>simp [subAvg,subWeight]
    | @insert i S hi ih=>rw [subAvg_insert p S i hi];simp only [ih];ring
  have E:=subAvg_integral S (fun _=>1)
  simp_rw [H,mul_one] at E
  simpa using E.symm

theorem outerWeight_total (S:Finset ι):∑T∈S.powerset,2*outerWeight S T=1:=by
  have H (p:ℝ):subAvg p S (fun _=>1)=1:=by
    induction S using Finset.induction_on with
    | empty=>simp [subAvg,subWeight]
    | @insert i S hi ih=>rw [subAvg_insert p S i hi];simp only [ih];ring
  have E:=subAvg_outer_integral S (fun _=>1)
  simp_rw [H,mul_one] at E
  rw [intervalIntegral.integral_const_mul,integral_id] at E
  norm_num at E
  exact E.symm

#print axioms subAvg_insert
#print axioms subAvg_sum
#print axioms subAvg_integral
#print axioms subAvg_outer_integral
#print axioms permWeight_total
#print axioms outerWeight_total
end
end MathProofs.TwoSureAffineEnvelope
