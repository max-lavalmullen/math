import MathProofs.DecisionDispatchPublicManyTargets
import MathProofs.DecisionDispatchPublicBitRealization
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {Z I:Type} [Fintype Z] [Fintype I]
abbrev ManyState(s:ℕ)(I:Type):= (SignedCenter s⊕Bool)⊕I
def publicManyWeights (s:ℕ) (a:ℕ→SignedCenter s⊕Bool→ℝ) (w:I→ℝ) (n:ℕ):ManyState s I→ℝ:=
  Sum.elim (a n) (fun i=>w i/(n:ℝ)^s)
def publicManyCounts (p:ℝ) (s:ℕ) (x:SignedCenter s⊕Bool→ℝ) (t:I→ℝ) (n:ℕ):ManyState s I→ℕ:=
  Sum.elim (fun i=>biasedGridIndex p n (Real.sqrt (n:ℝ)*x i))
           (fun i=>biasedGridIndex p n ((n:ℝ)*t i))
def publicManyFacts (p:ℝ) (s:ℕ) (x:SignedCenter s⊕Bool→ℝ) (t:I→ℝ) (n:ℕ) (i:ManyState s I):Fin n→Bool:=
  biasedCountFact n (publicManyCounts p s x t n i)
theorem public_many_counts_eventual (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (x:SignedCenter s⊕Bool→ℝ) (t:I→ℝ) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p):
    ∀ᶠ n:ℕ in atTop,∀ i,publicManyCounts p s x t n i≤n:=by
  have E:∀ᶠ n:ℕ in atTop,∀ i:SignedCenter s⊕Bool,
       0≤(n:ℝ)*p+Real.sqrt (n:ℝ)*x i ∧ (n:ℝ)*p+Real.sqrt (n:ℝ)*x i≤(n:ℝ):=
    Filter.eventually_all.mpr (fun i=>biased_central_grid_eventual p _ hp hp1)
  filter_upwards [E] with n H
  intro i;cases i with
  | inl i=>exact (biased_grid_bounds p n _ (H i).1 (H i).2).2.2
  | inr i=>exact (biased_macro_grid_bounds p (t i) n (hl i) (hu i)).2.2
def publicManyCountMoment (p:ℝ) (s j n:ℕ) (x:SignedCenter s⊕Bool→ℝ)
    (a:ℕ→SignedCenter s⊕Bool→ℝ) (w t:I→ℝ):ℝ:=
  ∑ i,publicManyWeights s a w n i*(centeredSum p (publicManyFacts p s x t n i)/Real.sqrt (n:ℝ))^j
theorem public_many_branch_count_exact (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (π b:Z→ℝ) (pn:∀ z,0≤π z) (w t:Z→I→ℝ)
    (wn:∀ z i,0≤w z i) (hl:∀ z i,-p≤t z i) (hu:∀ z i,t z i≤1-p)
    (bal:odd=true→∑ z,π z*(∑ i,w z i*(t z i)^(2*s+1))=0)
    (cap:∀ z,b z<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ x:Z→SignedCenter s⊕Bool→ℝ,∃ a:Z→ℕ→SignedCenter s⊕Bool→ℝ,
      ∀ᶠ n:ℕ in atTop,0<n∧
        (∀ z i,0≤publicManyWeights s (a z) (w z) n i)∧
        (∀ z i,publicManyCounts p s (x z) (t z) n i≤n)∧
        (∀ z j,j≤2*s+1→publicManyCountMoment p s j n (x z) (a z) (w z) (t z)=
          publicManyResidualTarget p s odd π b w t z j n+biasedTailMoment p s j (w z) (t z) n):=by
  obtain ⟨x,a,A⟩:=public_many_positive_central_laws p hp hp1 s hs odd π b pn w t wn hl hu bal cap
  have C:∀ᶠ n:ℕ in atTop,∀ z i,publicManyCounts p s (x z) (t z) n i≤n:=
    Filter.eventually_all.mpr (fun z=>public_many_counts_eventual p hp hp1 s (x z) (t z) (hl z) (hu z))
  refine ⟨x,a,?_⟩
  filter_upwards [A,C,eventually_gt_atTop (0:ℕ)] with n H G hn
  refine ⟨hn,?_,G,?_⟩
  · intro z i;cases i with
    | inl i=>exact (H z).1 i |>.le
    | inr i=>exact div_nonneg (wn z i) (by positivity)
  · intro z j hj
    unfold publicManyCountMoment
    simp_rw [publicManyFacts,biased_count_fact_sum p n _ (G z _)]
    rw [Fintype.sum_sum_type]
    change (∑ i:SignedCenter s⊕Bool,a z n i*
      (biasedGridNode p n (Real.sqrt (n:ℝ)*x z i)/Real.sqrt (n:ℝ))^j)+biasedTailMoment p s j (w z) (t z) n=_
    rw [(H z).2 ⟨j,by omega⟩]
theorem public_many_branch_low (p:ℝ) (s j n:ℕ) (odd:Bool) (π b:Z→ℝ) (w t:Z→I→ℝ) (z:Z)
    (h:j<2*s):
    publicManyResidualTarget p s odd π b w t z j n+biasedTailMoment p s j (w z) (t z) n=publicBitIIDMoment p j n:=by
  simp [publicManyResidualTarget,h]
theorem public_many_branch_even (p:ℝ) (s n:ℕ) (odd:Bool) (π b:Z→ℝ) (w t:Z→I→ℝ) (z:Z):
    publicManyResidualTarget p s odd π b w t z (2*s) n+biasedTailMoment p s (2*s) (w z) (t z) n=
      publicBitIIDMoment p (2*s) n+publicManyTailCost s w t z-b z:=by
  simp [publicManyResidualTarget];ring
theorem public_many_pool_odd (p:ℝ) (s n:ℕ) (π b:Z→ℝ) (w t:Z→I→ℝ) (ps:∑ z,π z=1):
    (∑ z,π z*(publicManyResidualTarget p s true π b w t z (2*s+1) n+
        biasedTailMoment p s (2*s+1) (w z) (t z) n))=publicBitIIDMoment p (2*s+1) n:=by
  simp only [publicManyResidualTarget,show ¬2*s+1<2*s by omega,show 2*s+1≠2*s by omega,if_false,if_true]
  simp_rw [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,ps,one_mul]
  unfold publicManyTailMoment;ring
#print axioms public_many_counts_eventual
#print axioms public_many_branch_count_exact
#print axioms public_many_branch_low
#print axioms public_many_branch_even
#print axioms public_many_pool_odd
end
end DecisionDispatch
