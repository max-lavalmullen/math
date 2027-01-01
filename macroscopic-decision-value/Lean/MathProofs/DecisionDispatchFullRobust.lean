import MathProofs.DecisionDispatchOperational
import MathProofs.DecisionDispatchRobust
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Y M A:Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype A] [DecidableEq A] [AddGroup A]
def RobustRandomPass (Q:J→Y→ℝ) (p:J→ℝ) (v:ℝ):Prop :=
  ∃ (U:Type) (I:Fintype U) (t:U→RandomDispatch J Y M A) (w:U→ℝ),
    (∀ u,0≤w u) ∧ (@Finset.univ U I).sum w=1 ∧
    ∀ q,priorValid p q→v≤∑ i,∑ x,q i x*(@Finset.univ U I).sum
      (fun u=>w u*randomDispatchPay Q (t u) i x)
def curryTable (t:DispatchTables J Y M A):PureDispatchTables J Y M A :=
  (fun y x=>t.1 (y,x),fun i m=>t.2 (i,m))
theorem random_pass_to_pure (Q:J→Y→ℝ) (p:J→ℝ) (v:ℝ)
    (H:RobustRandomPass (M:=M) (A:=A) Q p v) :
    RobustPurePass (M:=M) (A:=A) Q p v := by
  classical
  rcases H with ⟨U,I,t,w,WN,WS,H⟩
  letI := I
  let P := U×DispatchTables J Y M A
  let T:P→PureDispatchTables J Y M A:=fun u=>curryTable u.2
  let W:P→ℝ:=fun u=>w u.1*dispatchTableWeight (t u.1) u.2
  refine ⟨P,inferInstance,T,W,fun u=>mul_nonneg (WN u.1) (dispatch_table_weight_nonneg (t u.1) u.2),?_,?_⟩
  · change (∑ u:P,W u)=1
    unfold P W
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,dispatch_table_weight_sum,mul_one]
    exact WS
  · intro q hq
    have eq (i:J) (x:Facts J A) :
      (∑ u:P,W u*dispatchPay Q (T u).1 (T u).2 i x) =
      ∑ u:U,w u*randomDispatchPay Q (t u) i x := by
      unfold P W T curryTable
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl;intro u _
      rw [dispatch_mixture_exact Q (t u) i x,mul_sum]
      apply sum_congr rfl;intro a _
      unfold dispatchTablePay
      ring
    simp_rw [eq]
    exact H q hq
def pureRandom (t:PureDispatchTables J Y M A):RandomDispatch J Y M A where
  E := fun u a => if t.1 u.1 u.2=a then 1 else 0
  D := fun u a => if t.2 u.1 u.2=a then 1 else 0
  EN := by intro u a;split <;> norm_num
  DN := by intro u a;split <;> norm_num
  ES := by
    intro u
    rw [sum_eq_single (t.1 u.1 u.2)]
    · simp
    · intro a _ h;simp [Ne.symm h]
    · simp
  DS := by
    intro u
    rw [sum_eq_single (t.2 u.1 u.2)]
    · simp
    · intro a _ h;simp [Ne.symm h]
    · simp
theorem pure_random_pay (Q:J→Y→ℝ) (t:PureDispatchTables J Y M A) (i:J) (x:Facts J A) :
    randomDispatchPay Q (pureRandom t) i x=dispatchPay Q t.1 t.2 i x := by
  unfold randomDispatchPay dispatchPay pureRandom
  apply sum_congr rfl;intro y _
  rw [sum_eq_single (t.1 y x)]
  · simp
  · intro m _ h;simp [Ne.symm h]
  · simp
theorem pure_pass_to_random (Q:J→Y→ℝ) (p:J→ℝ) (v:ℝ)
    (H:RobustPurePass (M:=M) (A:=A) Q p v) :
    RobustRandomPass (M:=M) (A:=A) Q p v := by
  rcases H with ⟨U,I,t,w,WN,WS,H⟩
  letI:=I
  refine ⟨U,I,fun u=>pureRandom (t u),w,WN,WS,?_⟩
  intro q hq
  simp_rw [pure_random_pay]
  exact H q hq
/-- Full stochastic shared-seed robust threshold equals the best pure IID policy. -/
theorem full_robust_iid_threshold (Q:J→Y→ℝ) (p:J→ℝ) (pn:∀i,0≤p i) (v:ℝ):
    RobustRandomPass (M:=M) (A:=A) Q p v ↔
      ∃ t:PureDispatchTables J Y M A,v≤ iidValue Q p t := by
  constructor
  · intro h
    exact (robust_iid_threshold Q p pn v).mp (random_pass_to_pure Q p v h)
  · intro h
    exact pure_pass_to_random Q p v ((robust_iid_threshold Q p pn v).mpr h)
#print axioms random_pass_to_pure
#print axioms pure_pass_to_random
#print axioms full_robust_iid_threshold
end
end DecisionDispatch
