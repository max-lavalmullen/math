import MathProofs.DecisionDispatchBiasedResidualLaw
import MathProofs.DecisionDispatchBiasedCount
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
abbrev SignedCenter (s:ℕ):= (Fin s⊕Fin (s+1))⊕Fin (s+2)
variable {I:Type} [Fintype I]
def biasedSignedWeights (s:ℕ) (a:ℕ→SignedCenter s→ℝ) (w:I→ℝ) (n:ℕ):SignedCenter s⊕I→ℝ:=
  Sum.elim (a n) (fun i=>w i/(n:ℝ)^s)
def biasedSignedCounts (p:ℝ) (s:ℕ) (t:I→ℝ) (n:ℕ):SignedCenter s⊕I→ℕ:=
  Sum.elim (fun i=>biasedGridIndex p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i))
           (fun i=>biasedGridIndex p n ((n:ℝ)*t i))
def biasedSignedFacts (p:ℝ) (s:ℕ) (t:I→ℝ) (n:ℕ) (i:SignedCenter s⊕I):Fin n→Bool:=
  biasedCountFact n (biasedSignedCounts p s t n i)
theorem biased_signed_counts_eventual (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (t:I→ℝ) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p):
    ∀ᶠ n:ℕ in atTop,∀ i,biasedSignedCounts p s t n i≤n:=by
  have E:∀ᶠ n:ℕ in atTop,∀ i:SignedCenter s,
       0≤(n:ℝ)*p+Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i ∧
       (n:ℝ)*p+Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i≤(n:ℝ):=
    Filter.eventually_all.mpr (fun i=>biased_central_grid_eventual p _ hp hp1)
  filter_upwards [E] with n H
  intro i
  cases i with
  | inl i=>exact (biased_grid_bounds p n _ (H i).1 (H i).2).2.2
  | inr i=>exact (biased_macro_grid_bounds p (t i) n (hl i) (hu i)).2.2
/-- The signed residual law plus exact integer counts are sufficient to match
all iid centered sum moments. No limiting approximation appears in the equality. -/
theorem biased_signed_assembly (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (hs:0<s) (w t:I→ℝ) (wn:∀ i,0≤w i) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (balance:∑ i,w i*(t i)^(2*s+1)=0)
    (hb:0<∑ i,w i*(t i)^(2*s))
    (hb1:∑ i,w i*(t i)^(2*s)<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:ℕ→SignedCenter s→ℝ,
      ∀ᶠ n:ℕ in atTop,
        (∀ i,0≤biasedSignedWeights s a w n i) ∧
        (∀ i,biasedSignedCounts p s t n i≤n) ∧
        (∀ j:ℕ,j≤2*s+1→
          (∑ i,biasedSignedWeights s a w n i*(centeredSum p (biasedSignedFacts p s t n i))^j)=
          ∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x)^j):=by
  obtain ⟨a,A⟩:=biased_signed_residual_law p hp hp1 s hs w t wn hl hu balance hb hb1
  refine ⟨a,?_⟩
  filter_upwards [A,biased_signed_counts_eventual p hp hp1 s t hl hu,eventually_gt_atTop (0:ℕ)]
    with n h H hn
  constructor
  · intro i;cases i with
    | inl i=>exact (h.1 i).le
    | inr i=>exact div_nonneg (wn i) (by positivity)
  refine ⟨H,biased_unnormalize_moments p n (2*s+1) hn _ _ ?_⟩
  intro j hj
  simp_rw [biasedSignedFacts,biased_count_fact_sum p n _ (H _)]
  rw [Fintype.sum_sum_type]
  change (∑ i:SignedCenter s,a n i*
    (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/Real.sqrt (n:ℝ))^j)+
    biasedTailMoment p s j w t n=_
  have E:=h.2 ⟨j,by omega⟩
  change (∑ i:SignedCenter s,a n i*
    (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/Real.sqrt (n:ℝ))^j)=
      biasedResidualTarget p s j w t n at E
  rw [E,biasedResidualTarget,sub_add_cancel]
#print axioms biased_signed_counts_eventual
#print axioms biased_signed_assembly
end
end DecisionDispatch
