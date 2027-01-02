import MathProofs.DecisionDispatchExactValue
import MathProofs.DecisionDispatchFullRobust
namespace DecisionDispatch
open Finset
open DecisionFeedback (tableWeight table_weight_nonneg table_weight_sum table_expect)
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω]
structure KnownRows (J Ω:Type) where
  E : J×Ω→Bool→ℝ
  D : J×Bool→Bool→ℝ
  EN:∀ u v,0≤E u v
  ES:∀ u,∑ v,E u v=1
  DN:∀ u v,0≤D u v
  DS:∀ u,∑ v,D u v=1

def knownRandomSuccess (μ:Ω→ℝ) (p:J→ℝ) (Q:J→J→ℝ) (F:Ω→J→Bool)
    (t:KnownRows J Ω):ℝ :=
  ∑ ω,∑ y,∑ i,∑ m,μ ω*p i*Q i y*t.E (y,ω) m*t.D (i,m) (F ω i)
abbrev KnownTable (J Ω:Type):=(J×Ω→Bool)×(J×Bool→Bool)
def knownTableWeight (t:KnownRows J Ω) (a:KnownTable J Ω):ℝ :=
  tableWeight t.E a.1 * tableWeight t.D a.2
theorem known_table_mass (t:KnownRows J Ω):
    (∀ a,0≤knownTableWeight t a) ∧ (∑ a:KnownTable J Ω,knownTableWeight t a)=1 := by
  constructor
  · intro a
    exact mul_nonneg (table_weight_nonneg _ t.EN _) (table_weight_nonneg _ t.DN _)
  · unfold knownTableWeight
    simp only [Fintype.sum_prod_type,←mul_sum,table_weight_sum _ t.DS,mul_one,table_weight_sum _ t.ES]
theorem known_row_expectation (t:KnownRows J Ω) (u:J×Ω) (i:J) (b:Bool):
    (∑ a:KnownTable J Ω,knownTableWeight t a*(if a.2 (i,a.1 u)=b then 1 else 0)) =
      ∑ m,t.E u m*t.D (i,m) b := by
  unfold knownTableWeight
  rw [Fintype.sum_prod_type]
  have H (e:J×Ω→Bool):
      (∑ dec:J×Bool→Bool,tableWeight t.D dec*(if dec (i,e u)=b then 1 else 0))=t.D (i,e u) b:=by
    have A:=table_expect t.D t.DS (i,e u) (fun z=>if z=b then (1:ℝ) else 0)
    rw [sum_eq_single b] at A
    · simpa using A
    · intro z _ hz;simp [hz]
    · simp
  simp_rw [mul_assoc,←mul_sum,H]
  exact table_expect t.E t.ES u (fun m=>t.D (i,m) b)
theorem known_random_mixture (μ:Ω→ℝ) (p:J→ℝ) (Q:J→J→ℝ) (F:Ω→J→Bool)
    (t:KnownRows J Ω):
    knownRandomSuccess μ p Q F t =
      ∑ a:KnownTable J Ω,knownTableWeight t a*
        dispatchSuccess μ p Q F (fun y ω=>a.1 (y,ω)) (fun i m=>a.2 (i,m)) := by
  unfold knownRandomSuccess dispatchSuccess
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro ω _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro y _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro i _
  have H:=known_row_expectation t (y,ω) i (F ω i)
  calc
    _ = (μ ω*p i*Q i y)*(∑ m,t.E (y,ω) m*t.D (i,m) (F ω i)) := by
      rw [mul_sum];apply sum_congr rfl;intro m _;ring
    _ = _ := by
      rw [←H,mul_sum];apply sum_congr rfl;intro a _;ring
/-- Any independent local randomness and finite shared seed (independent of the
state and query) obeys the deterministic success upper bound. -/
theorem known_shared_upper {U:Type} [Fintype U] (μ:Ω→ℝ) (p:J→ℝ) (Q:J→J→ℝ) (F:Ω→J→Bool)
    (t:U→KnownRows J Ω) (w:U→ℝ) (wn:∀ u,0≤w u) (ws:∑ u,w u=1)
    (B:ℝ) (h:∀ e dec,dispatchSuccess μ p Q F e dec≤B):
    (∑ u,w u*knownRandomSuccess μ p Q F (t u))≤B := by
  calc
    _ ≤ ∑ u,w u*B := by
      apply sum_le_sum;intro u _
      apply mul_le_mul_of_nonneg_left _ (wn u)
      rw [known_random_mixture]
      obtain ⟨H,S⟩:=known_table_mass (t u)
      calc
        _ ≤ ∑ a:KnownTable J Ω,knownTableWeight (t u) a*B := by
          apply sum_le_sum;intro a _
          exact mul_le_mul_of_nonneg_left (h _ _) (H a)
        _=B:=by rw [←sum_mul,S,one_mul]
    _=B:=by rw [←sum_mul,ws,one_mul]
#print axioms known_table_mass
#print axioms known_row_expectation
#print axioms known_random_mixture
#print axioms known_shared_upper
end
end DecisionDispatch
