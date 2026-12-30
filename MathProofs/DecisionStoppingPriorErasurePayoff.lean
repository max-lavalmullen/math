import MathProofs.DecisionStoppingPriorErasureNested
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon
variable {S Ω A:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Ω]
/-- Expectations of functions of state and current signal depend only
on the prescribed statewise marginals, not the joint history law. -/
theorem prior_erasure_expectation (prior:S→ℝ) (r:ℕ→ℝ) (μ:Ω→ℝ)
    (sig:ℕ→Ω→Option S) (truth:Ω→S) (J:PriorErasureJoint prior r μ sig truth)
    (k:ℕ) (f:S→Option S→ℝ):
    (∑ x,μ x*f (truth x) (sig k x))=
      ∑ s,∑ v,prior s*erasureChannel (r k) s v*f s v:=by
  classical
  have E (x:Ω):μ x*f (truth x) (sig k x)=
      ∑ s:S,∑ v:Option S,(if truth x=s ∧ sig k x=v then μ x else 0)*f s v:=by
    simp only [ite_mul,zero_mul]
    simp_rw [show ∀ s v,(if truth x=s ∧ sig k x=v then μ x*f s v else 0)=
      (if truth x=s then (if sig k x=v then μ x*f s v else 0) else 0) by
        intro s v; by_cases h:truth x=s <;> simp [h]]
    simp
  simp_rw [E]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [←sum_mul,J]
/-- A single action rule, oracle on revelation and the selected blind
action on erasure, attains the baseline under every admissible coupling. -/
theorem prior_erasure_guess_payoff (prior:S→ℝ) (r:ℕ→ℝ) (μ:Ω→ℝ)
    (sig:ℕ→Ω→Option S) (truth:Ω→S) (J:PriorErasureJoint prior r μ sig truth)
    (k:ℕ) (u:S→A→ℝ) (M:S→ℝ) (oracle:S→A) (a0:A) (L:ℝ)
    (OR:∀ s,u s (oracle s)=M s)
    (B:∑ s,prior s*u s a0=(∑ s,prior s*M s)-L):
    (∑ x,μ x*u (truth x) ((sig k x).elim a0 oracle))=
      (∑ s,prior s*M s)-L*(1-r k):=by
  rw [prior_erasure_expectation prior r μ sig truth J k (fun s v=>u s (v.elim a0 oracle))]
  have E(s:S):(∑ v:Option S,prior s*erasureChannel (r k) s v*u s (v.elim a0 oracle))=
      (1-r k)*(prior s*u s a0)+r k*(prior s*M s):=by
    rw [Fintype.sum_option]
    simp [erasureChannel,ite_mul,mul_ite,OR]
    ring
  simp_rw [E,sum_add_distrib,←mul_sum,B]
  ring

theorem prior_erasure_restrict (prior:S→ℝ) (r:ℕ→ℝ) (μ:Ω→ℝ) (P:∀ x,0≤μ x)
    (Mass:∑ x,μ x=1) (sig:ℕ→Ω→Option S) (truth:Ω→S)
    (J:PriorErasureJoint prior r μ sig truth):
    (∑ x:{y:Ω//0<μ y},μ x.val)=1 ∧ PriorErasureJoint prior r
      (fun x:{y:Ω//0<μ y}=>μ x.val) (fun k x=>sig k x.val) (fun x=>truth x.val):=by
  refine ⟨?_,?_⟩
  · rw [positive_support_sum μ μ P (fun _ H=>H),Mass]
  · intro k s v
    exact (positive_support_sum μ (fun x=>if truth x=s ∧ sig k x=v then μ x else 0) P
      (fun x Z=>by simp [Z])).trans (J k s v)

theorem prior_erasure_oracle_expectation (prior:S→ℝ) (r:ℕ→ℝ) (μ:Ω→ℝ)
    (sig:ℕ→Ω→Option S) (truth:Ω→S) (J:PriorErasureJoint prior r μ sig truth)
    (k:ℕ) (M:S→ℝ):
    ∑ x,μ x*M (truth x)=∑ s,prior s*M s:=by
  rw [prior_erasure_expectation prior r μ sig truth J k (fun s _=>M s)]
  apply sum_congr rfl
  intro s _
  rw [←sum_mul,←mul_sum,Fintype.sum_option]
  simp [erasureChannel]
#print axioms prior_erasure_expectation
#print axioms prior_erasure_guess_payoff
#print axioms prior_erasure_restrict
#print axioms prior_erasure_oracle_expectation
end
end DecisionStoppingGeneralPayoff
