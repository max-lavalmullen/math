import MathProofs.DecisionDispatchBiasedInformationLeaf
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω L:Type} [Fintype J] [DecidableEq J] [Fintype Ω] [Fintype L]
/-- Any finite randomized mixture of terminal cylinder leaves, including
an adaptive deterministic query tree, has no positive expected option
surplus when each leaf discloses fewer than k facts and the exercise
threshold dominates all possible inspected centered contributions.
No independence between hidden coordinates beyond the stated marginals
is required. The weights may be any nonnegative action probabilities;
a disjoint partition is necessary for policy interpretation, not the bound. -/
theorem biased_adaptive_query_no_surplus (p a:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (M:biasedMarginal p μ F k) (mn:∀ ω,0≤μ ω)
    (S:L→Finset J) (y:L→J→Bool) (d:L→ℝ) (dn:∀ l,0≤d l)
    (hs:∀ l,(S l).card<k)
    (ha:∀ l,((S l).card:ℝ)*(1-p)≤(Fintype.card J:ℝ)*a):
    ∑ ω,μ ω*(∑ l,d l*marginalMatch (S l) (F ω) (y l))*
      (centeredSum p (F ω)-(Fintype.card J:ℝ)*a)≤0:=by
  calc
    _=∑ l,d l*(∑ ω,μ ω*marginalMatch (S l) (F ω) (y l)*
      (centeredSum p (F ω)-(Fintype.card J:ℝ)*a)):=by
      simp_rw [mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl;intro l _
      apply sum_congr rfl;intro ω _;ring
    _≤0:=sum_nonpos fun l _=>mul_nonpos_of_nonneg_of_nonpos (dn l)
      (biased_leaf_no_positive_surplus p a μ F k M mn (S l) (hs l) (y l) (ha l))
#print axioms biased_adaptive_query_no_surplus
end
end DecisionDispatch
