import MathProofs.DecisionDispatchWalsh
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
/-- Once all proper nonempty even Walsh moments vanish, an even payoff
is determined by its constant and top parity coefficients. -/
theorem even_payoff_top_parity (μ:Ω→ℝ) (F:Ω→J→Bool) (f:(J→Bool)→ℝ)
    (hn:0<Fintype.card J) (mass:∑ ω,μ ω=1)
    (even:∀ x,f (fun i=> !(x i))=f x)
    (mom:∀ S:Finset J,S.Nonempty→S≠univ→Even S.card→∑ ω,μ ω*walsh S (F ω)=0):
    (∑ ω,μ ω*f (F ω))=walshCoeff f ∅+walshCoeff f univ*(∑ ω,μ ω*walsh univ (F ω)) := by
  classical
  let M (S:Finset J):ℝ:=∑ ω,μ ω*walsh S (F ω)
  have U:(univ:Finset J)≠∅:=by
    intro h;have C:=congrArg Finset.card h;simp at C;omega
  rw [walsh_expect]
  change (∑ S:Finset J,walshCoeff f S*M S)=_
  have E (S:Finset J):walshCoeff f S*M S=
      (if S=∅ then walshCoeff f ∅ else 0)+
      (if S=univ then walshCoeff f univ*M univ else 0) := by
    by_cases h:S=∅
    · subst S
      simp [M,walsh,mass,U.symm]
    · by_cases h':S=univ
      · subst S;simp [U]
      · simp only [if_neg h,if_neg h',zero_add]
        rcases Nat.even_or_odd S.card with ev|od
        · rw [show M S=0 from mom S (Finset.nonempty_iff_ne_empty.mpr h) h' ev,mul_zero]
        · rw [odd_walsh_zero f S even od,zero_mul]
  calc
    _ = ∑ S:Finset J,((if S=∅ then walshCoeff f ∅ else 0)+(if S=univ then walshCoeff f univ*M univ else 0)) :=
      sum_congr rfl (fun S _=>E S)
    _ = _ := by rw [sum_add_distrib];simp [M]
theorem top_parity_moment_bound (μ:Ω→ℝ) (F:Ω→J→Bool)
    (pn:∀ ω,0≤μ ω) (mass:∑ ω,μ ω=1):
    |∑ ω,μ ω*walsh univ (F ω)|≤1 := by
  calc
    _ ≤ ∑ ω,|μ ω*walsh univ (F ω)|:=abs_sum_le_sum_abs ..
    _ =∑ ω,μ ω:=by
      apply sum_congr rfl;intro ω _
      rcases walsh_sign univ (F ω) with h|h <;> simp [h,abs_of_nonneg (pn ω)]
    _=1:=mass
theorem even_payoff_parity_upper (μ:Ω→ℝ) (F:Ω→J→Bool) (f:(J→Bool)→ℝ)
    (hn:0<Fintype.card J) (pn:∀ ω,0≤μ ω) (mass:∑ ω,μ ω=1)
    (even:∀ x,f (fun i=> !(x i))=f x)
    (mom:∀ S:Finset J,S.Nonempty→S≠univ→Even S.card→∑ ω,μ ω*walsh S (F ω)=0):
    (∑ ω,μ ω*f (F ω))≤walshCoeff f ∅+|walshCoeff f univ| := by
  rw [even_payoff_top_parity μ F f hn mass even mom]
  have H:=top_parity_moment_bound μ F pn mass
  have P:=mul_le_mul_of_nonneg_left H (abs_nonneg (walshCoeff f univ))
  have L:=le_abs_self (walshCoeff f univ*(∑ ω,μ ω*walsh univ (F ω)))
  rw [abs_mul] at L
  linarith
#print axioms even_payoff_top_parity
#print axioms top_parity_moment_bound
#print axioms even_payoff_parity_upper
end
end DecisionDispatch
