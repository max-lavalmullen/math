import MathProofs.DecisionDispatchPublicManyStrictRaw
import MathProofs.DecisionDispatchPersuasionOperational
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq J]
def publicManySelected (s:ℕ) (label:I→Option J) (j:J) (v:ManyState s I):ℝ:=
  Sum.elim (fun _=>0) (fun i=>if label i=some j then 1 else 0) v

def publicManyRow (s:ℕ) (a:ℕ→SignedCenter s⊕Bool→ℝ) (w:I→ℝ) (label:I→Option J)
    (n:ℕ) (j:J) (v:(ManyState s I)×Equiv.Perm (Fin n)):ℝ:=
  biasedOrbitMass (publicManyWeights s a w n) v*publicManySelected s label j v.1

theorem public_many_orbit_selected (p:ℝ) (s n:ℕ) (x:SignedCenter s⊕Bool→ℝ) (a:ℕ→SignedCenter s⊕Bool→ℝ) (w t:I→ℝ)
    (label:I→Option J) (j:J) (f:ℝ→ℝ):
    (∑ v,publicManyRow s a w label n j v*
      f (centeredFraction p (biasedOrbitFact (publicManyFacts p s x t n) v))) =
      ∑ i:ManyState s I,publicManyWeights s a w n i*publicManySelected s label j i*
      f (centeredFraction p (publicManyFacts p s x t n i)):=by
  have H:=biased_orbit_payoff p (fun i=>publicManyWeights s a w n i*publicManySelected s label j i)
    (publicManyFacts p s x t n) (fun x=>f (x/(n:ℝ)))
  unfold publicManyRow biasedOrbitMass at *
  simp only [centeredFraction,Fintype.card_fin] at *
  convert H using 1
  apply sum_congr rfl
  intro i _
  ring

theorem public_many_scaled_row_exact (p:ℝ) (s n:ℕ) (x:SignedCenter s⊕Bool→ℝ) (a:ℕ→SignedCenter s⊕Bool→ℝ)
    (w t:I→ℝ) (label:I→Option J) (j:J) (f:ℝ→ℝ) (hn:0 < n)
    (counts:∀ i,publicManyCounts p s x t n i≤n):
    (n:ℝ)^s*(∑ v,publicManyRow s a w label n j v*
      f (centeredFraction p (biasedOrbitFact (publicManyFacts p s x t n) v))) =
      ∑ i,w i*(if label i=some j then 1 else 0)*f (biasedGridNode p n ((n:ℝ)*t i)/(n:ℝ)):=by
  rw [public_many_orbit_selected,Fintype.sum_sum_type]
  simp only [publicManyWeights,publicManySelected,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,sum_const_zero,zero_add]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have E:centeredFraction p (publicManyFacts p s x t n (Sum.inr i))=
     biasedGridNode p n ((n:ℝ)*t i)/(n:ℝ):=by
    unfold centeredFraction publicManyFacts
    rw [Fintype.card_fin,biased_count_fact_sum p n _ (counts _)]
    rfl
  rw [E]
  have N:0<(n:ℝ):=by exact_mod_cast hn
  field_simp [ne_of_gt N]
  <;> ring

/-- The labelled construction really defines disjoint selected signals
and a nonnegative unselected remainder at every state. -/
theorem public_many_selected_partition (s:ℕ) (label:I→Option J) (v:ManyState s I):
    (∀ j,0≤publicManySelected s label j v) ∧
    (∑ j,publicManySelected s label j v)≤1:=by
  cases v with
  | inl i => simp [publicManySelected]
  | inr i =>
    cases h:label i with
    | none => simp [publicManySelected,h]
    | some j =>
      constructor
      · intro k;unfold publicManySelected;simp only [Sum.elim_inr,h,Option.some.injEq];split <;> norm_num
      · simp [publicManySelected,h]

theorem public_many_row_partition (s n:ℕ) (a:ℕ→SignedCenter s⊕Bool→ℝ) (w:I→ℝ)
    (label:I→Option J) (v:(ManyState s I)×Equiv.Perm (Fin n))
    (mn:0≤biasedOrbitMass (publicManyWeights s a w n) v):
    (∀ j,0≤publicManyRow s a w label n j v) ∧
    (∑ j,publicManyRow s a w label n j v)≤biasedOrbitMass (publicManyWeights s a w n) v:=by
  obtain ⟨N,S⟩:=public_many_selected_partition s label v.1
  constructor
  · intro j;unfold publicManyRow;exact mul_nonneg mn (N j)
  · simp only [publicManyRow,←mul_sum]
    exact (mul_le_mul_of_nonneg_left S mn).trans_eq (mul_one _)
#print axioms public_many_orbit_selected
#print axioms public_many_scaled_row_exact
#print axioms public_many_selected_partition
#print axioms public_many_row_partition
end
end DecisionDispatch
