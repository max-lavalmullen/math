import MathProofs.DecisionDispatchBiasedRealization
import MathProofs.DecisionDispatchBiasedEvenRealization
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq J]
def persuasionSelected (s:ℕ) (label:I→Option J) (j:J) (v:SignedCenter s⊕I):ℝ:=
  Sum.elim (fun _=>0) (fun i=>if label i=some j then 1 else 0) v

def persuasionRow (s:ℕ) (a:ℕ→SignedCenter s→ℝ) (w:I→ℝ) (label:I→Option J)
    (n:ℕ) (j:J) (v:(SignedCenter s⊕I)×Equiv.Perm (Fin n)):ℝ:=
  biasedOrbitMass (biasedSignedWeights s a w n) v*persuasionSelected s label j v.1

def persuasionRareMass (w:I→ℝ) (label:I→Option J) (j:J):ℝ:=
  ∑ i,w i*(if label i=some j then 1 else 0)

def persuasionRareMean (w t:I→ℝ) (label:I→Option J) (j:J):ℝ:=
  (∑ i,w i*(if label i=some j then 1 else 0)*t i)/persuasionRareMass w label j

theorem persuasion_orbit_selected (p:ℝ) (s n:ℕ) (a:ℕ→SignedCenter s→ℝ) (w t:I→ℝ)
    (label:I→Option J) (j:J) (f:ℝ→ℝ):
    (∑ v,persuasionRow s a w label n j v*
      f (centeredFraction p (biasedOrbitFact (biasedSignedFacts p s t n) v))) =
      ∑ i:SignedCenter s⊕I,biasedSignedWeights s a w n i*persuasionSelected s label j i*
      f (centeredFraction p (biasedSignedFacts p s t n i)):=by
  have H:=biased_orbit_payoff p (fun i=>biasedSignedWeights s a w n i*persuasionSelected s label j i)
    (biasedSignedFacts p s t n) (fun x=>f (x/(n:ℝ)))
  unfold persuasionRow biasedOrbitMass at *
  simp only [centeredFraction,Fintype.card_fin] at *
  convert H using 1
  apply sum_congr rfl
  intro i _
  ring

theorem persuasion_scaled_row_exact (p:ℝ) (s n:ℕ) (a:ℕ→SignedCenter s→ℝ)
    (w t:I→ℝ) (label:I→Option J) (j:J) (f:ℝ→ℝ) (hn:0 < n)
    (counts:∀ i,biasedSignedCounts p s t n i≤n):
    (n:ℝ)^s*(∑ v,persuasionRow s a w label n j v*
      f (centeredFraction p (biasedOrbitFact (biasedSignedFacts p s t n) v))) =
      ∑ i,w i*(if label i=some j then 1 else 0)*f (biasedGridNode p n ((n:ℝ)*t i)/(n:ℝ)):=by
  rw [persuasion_orbit_selected,Fintype.sum_sum_type]
  simp only [biasedSignedWeights,persuasionSelected,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,sum_const_zero,zero_add]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have E:centeredFraction p (biasedSignedFacts p s t n (Sum.inr i))=
     biasedGridNode p n ((n:ℝ)*t i)/(n:ℝ):=by
    unfold centeredFraction biasedSignedFacts
    rw [Fintype.card_fin,biased_count_fact_sum p n _ (counts _)]
    rfl
  rw [E]
  have N:0<(n:ℝ):=by exact_mod_cast hn
  field_simp [ne_of_gt N]
  <;> ring

/-- Strict-budget raw atoms implement all selected posterior means with
exact scaled signal masses. The same genuine marginal law works for every
signal in the finite list. Unselected labels remain in the pooled signal. -/
theorem persuasion_joint_operational_realization (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (hs:0 < s) (odd:Bool) (w t:I→ℝ)
    (wn:∀ i,0≤w i) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (balance:odd=true → ∑ i,w i*(t i)^(2*s+1)=0)
    (hb:0<∑ i,w i*(t i)^(2*s))
    (hb1:∑ i,w i*(t i)^(2*s)<(s.factorial:ℝ)*(p*(1-p))^s)
    (label:I→Option J):
    ∃ a:ℕ→SignedCenter s→ℝ,
      (∀ᶠ n:ℕ in atTop,
        (∀ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),0≤biasedOrbitMass (biasedSignedWeights s a w n) v)∧
        (∑ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),biasedOrbitMass (biasedSignedWeights s a w n) v=1)∧
        biasedMarginal p (biasedOrbitMass (J:=Fin n) (biasedSignedWeights s a w n))
          (biasedOrbitFact (biasedSignedFacts p s t n)) (2*s+(if odd then 1 else 0))) ∧
      (∀ᶠ n:ℕ in atTop,∀ j,
        (n:ℝ)^s*(∑ v,persuasionRow s a w label n j v)=persuasionRareMass w label j) ∧
      (∀ j,0<persuasionRareMass w label j →
        Tendsto (fun n:ℕ=>
          (∑ v,persuasionRow s a w label n j v*centeredFraction p
            (biasedOrbitFact (biasedSignedFacts p s t n) v))/
          (∑ v,persuasionRow s a w label n j v)) atTop (𝓝 (persuasionRareMean w t label j))):=by
  have assemb:∃ a:ℕ→SignedCenter s→ℝ,
       ∀ᶠ n:ℕ in atTop,
        (∀ i,0≤biasedSignedWeights s a w n i) ∧
        (∀ i,biasedSignedCounts p s t n i≤n) ∧
        (∀ k:ℕ,k≤2*s+(if odd then 1 else 0)→
          (∑ i,biasedSignedWeights s a w n i*(centeredSum p (biasedSignedFacts p s t n i))^k)=
          ∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x)^k):=by
    cases h:odd
    · simpa [h] using biased_even_assembly p hp hp1 s hs w t wn hl hu hb hb1
    · simpa [h] using biased_signed_assembly p hp hp1 s hs w t wn hl hu (balance h) hb hb1
  obtain ⟨a,A⟩:=assemb
  refine ⟨a,?_,?_,?_⟩
  · filter_upwards [A] with n H
    exact ⟨biased_orbit_mass_nonneg _ H.1,biased_orbit_marginal_of_power_match p n _ _ _ H.2.2⟩
  · filter_upwards [A,eventually_gt_atTop (0:ℕ)] with n H hn
    intro j
    simpa [persuasionRareMass] using persuasion_scaled_row_exact p s n a w t label j (fun _=>1) hn H.2.1
  · intro j hj
    let b:=persuasionRareMass w label j
    have C:Tendsto (fun n:ℕ=>(∑ i,w i*(if label i=some j then 1 else 0)*
      (biasedGridNode p n ((n:ℝ)*t i)/(n:ℝ)))) atTop
      (𝓝 (∑ i,w i*(if label i=some j then 1 else 0)*t i)):=by
      apply tendsto_finset_sum
      intro i _
      exact (biased_macro_normalized_limit p (t i) (hl i) (hu i)).const_mul _
    have Q:=C.div_const b
    apply Q.congr'
    filter_upwards [A,eventually_gt_atTop (0:ℕ)] with n H hn
    have B:=persuasion_scaled_row_exact p s n a w t label j (fun x=>x) hn H.2.1
    have E:=persuasion_scaled_row_exact p s n a w t label j (fun _=>1) hn H.2.1
    simp only [mul_one] at E
    have N:0<(n:ℝ):=by exact_mod_cast hn
    change (∑ i,w i*(if label i=some j then 1 else 0)*
      (biasedGridNode p n ((n:ℝ)*t i)/(n:ℝ)))/b=_
    rw [←B]
    change (n:ℝ)^s*_ / b=_
    rw [show b=(n:ℝ)^s*(∑ v,persuasionRow s a w label n j v) from E.symm]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ N.ne')]
#print axioms persuasion_orbit_selected
#print axioms persuasion_scaled_row_exact
#print axioms persuasion_joint_operational_realization
end
end DecisionDispatch
