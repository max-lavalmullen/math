import MathProofs.DecisionDispatchBiasedAssembly
import MathProofs.DecisionDispatchBiasedEvenResidual
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
theorem biased_even_assembly (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (hs:0<s) (w t:I→ℝ) (wn:∀ i,0≤w i) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (hb:0<∑ i,w i*(t i)^(2*s))
    (hb1:∑ i,w i*(t i)^(2*s)<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:ℕ→SignedCenter s→ℝ,
      ∀ᶠ n:ℕ in atTop,
        (∀ i,0≤biasedSignedWeights s a w n i) ∧
        (∀ i,biasedSignedCounts p s t n i≤n) ∧
        (∀ j:ℕ,j≤2*s→
          (∑ i,biasedSignedWeights s a w n i*(centeredSum p (biasedSignedFacts p s t n i))^j)=
          ∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x)^j):=by
  obtain ⟨a,A⟩:=biased_even_residual_law p hp hp1 s hs w t hl hu hb hb1
  refine ⟨a,?_⟩
  filter_upwards [A,biased_signed_counts_eventual p hp hp1 s t hl hu,eventually_gt_atTop (0:ℕ)]
    with n h H hn
  constructor
  · intro i;cases i with
    | inl i=>exact (h.1 i).le
    | inr i=>exact div_nonneg (wn i) (by positivity)
  refine ⟨H,biased_unnormalize_moments p n (2*s) hn _ _ ?_⟩
  intro j hj
  simp_rw [biasedSignedFacts,biased_count_fact_sum p n _ (H _)]
  rw [Fintype.sum_sum_type]
  change (∑ i:SignedCenter s,a n i*
    (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/Real.sqrt (n:ℝ))^j)+
    biasedTailMoment p s j w t n=_
  have E:=h.2 j hj
  change (∑ i:SignedCenter s,a n i*
    (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/Real.sqrt (n:ℝ))^j)=
      biasedResidualTarget p s j w t n at E
  rw [E,biasedResidualTarget,sub_add_cancel]
#print axioms biased_even_assembly
end
end DecisionDispatch
