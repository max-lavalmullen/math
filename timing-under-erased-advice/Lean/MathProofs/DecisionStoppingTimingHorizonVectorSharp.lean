import MathProofs.DecisionStoppingTimingHorizonVector
import MathProofs.DecisionStoppingTimingHorizonSharp
namespace DecisionStoppingTiming.Horizon
open Finset
noncomputable section

theorem cost_by_prefix (d p:ℕ→ℝ) (n:ℕ):
    (∑ k ∈ range (n+1),d k*p k)+
      ∑ k ∈ range n,(d (k+1)-d k)*partialMass p k=d n*partialMass p n:=by
  induction n with
  | zero => simp [partialMass]
  | succ n ih =>
    rw [sum_range_succ (f:=fun k=>d k*p k),sum_range_succ (f:=fun k=>(d (k+1)-d k)*partialMass p k)]
    have E:partialMass p (n+1)=partialMass p n+p (n+1):=by
      unfold partialMass;rw [sum_range_succ]
    rw [E]
    nlinarith only [ih]

theorem delta_sum (d:ℕ→ℝ) (n:ℕ):
    (∑ k ∈ range n,(d (k+1)-d k))=d n-d 0:=by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];ring

/-- Under any dependence, the first reveal CDF dominates the marginal
revealing probability. The entire fixed-cost vector bound is attained
by erasures with these marginal revealing probabilities. -/
theorem reveal_vector_cost (d p:ℕ→ℝ) (n:ℕ) (D0:d 0=0)
    (DM:∀ k,d k≤d (k+1)) (U:∀ k,k≤n→d k≤1)
    (T:partialMass p n=1)
    (F:∀ k,k<n→1-d n+d k≤partialMass p k):
    d n-(∑ k ∈ range (n+1),d k*p k)≥costVectorBound d n:=by
  have Z:=cost_by_prefix d p n
  rw [T,mul_one] at Z
  have G:(∑ k ∈ range n,(d (k+1)-d k)*(1-d n+d k))≤
      ∑ k ∈ range n,(d (k+1)-d k)*partialMass p k:=by
    exact sum_le_sum fun k K=>mul_le_mul_of_nonneg_left (F k (mem_range.mp K)) (sub_nonneg.mpr (DM k))
  have EQ:(∑ k ∈ range n,(d (k+1)-d k)*(1-d n+d k))=costVectorBound d n:=by
    unfold costVectorBound
    have V:(∑ k ∈ range n,max 0 (1-d (k+1))*(d (k+1)-d k))=
      ∑ k ∈ range n,(1-d (k+1))*(d (k+1)-d k):=by
      apply sum_congr rfl
      intro k K
      rw [max_eq_right (sub_nonneg.mpr (U _ (by have KK:=mem_range.mp K;omega)))]
    -- These two sums are not generally equal? Their difference is
    -- Σ Δd*(d_{k+1}+d_k-d_n), a telescoping square.
    rw [V]
    have A:(∑ k ∈ range n,(d (k+1)-d k)*(1-d n+d k))-
      (∑ k ∈ range n,(1-d (k+1))*(d (k+1)-d k))=
      ∑ k ∈ range n,((d (k+1))^2-(d k)^2-d n*(d (k+1)-d k)):=by
      rw [←sum_sub_distrib]
      apply sum_congr rfl;intro k _;ring
    have Q : (∑ k ∈ range n, ((d (k+1))^2-(d k)^2))=d n^2-d 0^2:=delta_sum (fun j=>d j^2) n
    rw [sum_sub_distrib,←mul_sum,delta_sum,Q,D0] at A
    nlinarith only [A]
  linarith only [Z,G,EQ]

theorem vector_truncate (d:ℕ→ℝ) (m n:ℕ) (M:m≤n)
    (U:∀ k,m<k→k≤n→1≤d k):costVectorBound d n=costVectorBound d m:=by
  induction n,M using Nat.le_induction with
  | base => rfl
  | succ k K ih =>
    unfold costVectorBound at *
    rw [sum_range_succ,ih (fun j J K' => U j J (by omega)),max_eq_left (by linarith [U (k+1) (by omega) (le_rfl)])]
    ring

/-- A finite cutoff with all earlier costs at most one and all later
costs at least one always exists for a monotone nonnegative schedule. -/
theorem cost_cutoff (d:ℕ→ℝ) (n:ℕ) (D0:d 0=0) (DM:∀ k,d k≤d (k+1)):
    ∃ m : ℕ, m ≤ n ∧ (∀ k, k ≤ m → d k ≤ 1) ∧ (∀ k, m < k → k ≤ n → 1 ≤ d k):=by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_,?_⟩
    · intro k K
      have E:k=0:=by omega
      rw [E,D0]
      norm_num
    · intro k A B;omega
  | succ n ih =>
    obtain ⟨m,M,A,B⟩:=ih
    by_cases H:d (n+1)≤1
    · refine ⟨n+1,le_rfl,?_,?_⟩
      · intro k K
        have Z:Monotone d:=monotone_nat_of_le_succ DM
        exact (Z K).trans H
      · intro k A B;omega
    · refine ⟨m,by omega,A,?_⟩
      intro k K L
      by_cases E:k=n+1
      · rw [E];exact le_of_lt (lt_of_not_ge H)
      · exact B k K (by omega)

#print axioms reveal_vector_cost
#print axioms vector_truncate
#print axioms cost_cutoff
end
end DecisionStoppingTiming.Horizon
