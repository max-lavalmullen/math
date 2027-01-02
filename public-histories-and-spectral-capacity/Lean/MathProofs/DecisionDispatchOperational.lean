import MathProofs.DecisionDispatchSymmetrization
import MathProofs.DecisionFeedbackRandomRows
namespace DecisionDispatch
open Finset
open DecisionFeedback (tableWeight table_weight_nonneg table_weight_sum table_expect)
noncomputable section
variable {J Y M A : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype A] [DecidableEq A] [AddGroup A]

structure RandomDispatch (J Y M A:Type) [Fintype M] [Fintype A] where
  E : Y×Facts J A→M→ℝ
  D : J×M→A→ℝ
  EN:∀ u v,0≤E u v
  ES:∀ u,∑ v,E u v=1
  DN:∀ u v,0≤D u v
  DS:∀ u,∑ v,D u v=1

def randomDispatchPay (Q:J→Y→ℝ) (p:RandomDispatch J Y M A) (i:J) (x:Facts J A):ℝ :=
  ∑ y,∑ m,Q i y*p.E (y,x) m*p.D (i,m) (x i)

abbrev DispatchTables (J Y M A:Type):= (Y×Facts J A→M) × (J×M→A)
def dispatchTableWeight (p:RandomDispatch J Y M A) (t:DispatchTables J Y M A):ℝ :=
  tableWeight p.E t.1*tableWeight p.D t.2
def dispatchTablePay (Q:J→Y→ℝ) (t:DispatchTables J Y M A) (i:J) (x:Facts J A):ℝ :=
  dispatchPay Q (fun y x=>t.1 (y,x)) (fun i m=>t.2 (i,m)) i x

theorem dispatch_table_weight_nonneg (p:RandomDispatch J Y M A) (t:DispatchTables J Y M A):
    0≤dispatchTableWeight p t:=
  mul_nonneg (table_weight_nonneg p.E p.EN _) (table_weight_nonneg p.D p.DN _)

theorem dispatch_table_weight_sum (p:RandomDispatch J Y M A):
    (∑ t:DispatchTables J Y M A,dispatchTableWeight p t)=1 := by
  unfold dispatchTableWeight
  simp only [Fintype.sum_prod_type,←mul_sum,table_weight_sum _ p.DS,mul_one,table_weight_sum _ p.ES]

theorem dispatch_decoder_expect (p:RandomDispatch J Y M A) (i:J) (m:M) (a:A):
    (∑ d:J×M→A,tableWeight p.D d*(if d (i,m)=a then 1 else 0))=p.D (i,m) a := by
  have H:=table_expect p.D p.DS (i,m) (fun z=>if z=a then (1:ℝ) else 0)
  rw [sum_eq_single a] at H
  · simpa using H
  · intro z _ hz;simp [hz]
  · simp

theorem dispatch_mixture_exact (Q:J→Y→ℝ) (p:RandomDispatch J Y M A) (i:J) (x:Facts J A):
    randomDispatchPay Q p i x=∑ t:DispatchTables J Y M A,dispatchTableWeight p t*dispatchTablePay Q t i x := by
  symm
  unfold dispatchTableWeight dispatchTablePay dispatchPay
  rw [Fintype.sum_prod_type]
  have H (e:Y×Facts J A→M):
    (∑ d:J×M→A,tableWeight p.D d*(∑ y,Q i y*(if d (i,e (y,x))=x i then 1 else 0)))=
    ∑ y,Q i y*p.D (i,e (y,x)) (x i) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro y _
    calc
      _ = ∑ d:J×M→A,Q i y*(tableWeight p.D d*(if d (i,e (y,x))=x i then 1 else 0)) := by
        apply sum_congr rfl;intro d _;ring
      _ = _ := by rw [←mul_sum,dispatch_decoder_expect]
  simp_rw [mul_assoc,←mul_sum,H]
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold randomDispatchPay
  apply sum_congr rfl;intro y _
  calc
    _ = Q i y*(∑ e:Y×Facts J A→M,tableWeight p.E e*p.D (i,e (y,x)) (x i)) := by
      rw [mul_sum];apply sum_congr rfl;intro e _;ring
    _ = _ := by rw [table_expect p.E p.ES (y,x) (fun m=>p.D (i,m) (x i)),mul_sum];apply sum_congr rfl;intro m _;ring

#print axioms dispatch_table_weight_sum
#print axioms dispatch_mixture_exact
end
end DecisionDispatch
