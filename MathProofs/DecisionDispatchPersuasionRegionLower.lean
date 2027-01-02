import MathProofs.DecisionDispatchPersuasionBalancedFinite
import MathProofs.DecisionDispatchPersuasionSignalValidity
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Strict interior sufficiency of the full odd posterior-moment region:
all requested positive masses and means are implemented simultaneously. -/
theorem persuasion_odd_region_strict_sufficient (p:ℝ) (hp:0 < p) (hp1:p<1)
    (s:ℕ) (hs:0 < s) (b y:J→ℝ) (bn:∀ j,0≤b j)
    (x:ℝ×ℝ) (hx:x∈persuasionJoint p (1-p) (2*s) b y)
    (pos:0<x.2+persuasionResidual p (1-p) x.1)
    (budget:x.2+persuasionResidual p (1-p) x.1<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ (I:Type) (_:Fintype I) (w t:I→ℝ) (label:I→Option J)
      (a:ℕ→SignedCenter s→ℝ),
      (∀ᶠ n:ℕ in atTop,
        (∀ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),0≤biasedOrbitMass (biasedSignedWeights s a w n) v)∧
        (∑ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),biasedOrbitMass (biasedSignedWeights s a w n) v=1)∧
        biasedMarginal p (biasedOrbitMass (J:=Fin n) (biasedSignedWeights s a w n))
          (biasedOrbitFact (biasedSignedFacts p s t n)) (2*s+1) ∧
        (∀ j v,0≤persuasionRow s a w label n j v) ∧
        (∀ v,∑ j,persuasionRow s a w label n j v≤biasedOrbitMass (biasedSignedWeights s a w n) v) ∧
        (∀ j,(n:ℝ)^s*(∑ v,persuasionRow s a w label n j v)=b j)) ∧
      (∀ j,0 < b j → Tendsto (fun n:ℕ=>
          (∑ v,persuasionRow s a w label n j v*centeredFraction p
            (biasedOrbitFact (biasedSignedFacts p s t n) v))/
          (∑ v,persuasionRow s a w label n j v)) atTop (𝓝 (y j))):=by
  obtain ⟨I,inst,w,t,L,wn,tl,tu,WM,MY,O,E⟩:=persuasion_balanced_finite p (1-p) hp (sub_pos.mpr hp1) s b y bn x hx
  letI:Fintype I:=inst
  obtain ⟨a,V,M,Y⟩:=persuasion_joint_operational_realization p hp hp1 s hs true w t wn tl tu
    (fun _=>O) (by rw [E];exact pos) (by rw [E];exact budget) L
  refine ⟨I,inst,w,t,L,a,?_,?_⟩
  · filter_upwards [V,M] with n H Z
    obtain ⟨N,S,B⟩:=H
    refine ⟨N,S,by simpa using B,?_,?_,?_⟩
    · intro j v;exact (persuasion_row_partition s n a w L v (N v)).1 j
    · intro v;exact (persuasion_row_partition s n a w L v (N v)).2
    · intro j;rw [Z j,WM j]
  · intro j hj
    have Q:=Y j (by rw [WM j];exact hj)
    have H:persuasionRareMean w t L j=y j:=by
      unfold persuasionRareMean
      rw [MY j,WM j]
      exact mul_div_cancel_left₀ _ (ne_of_gt hj)
    rw [H] at Q
    exact Q
#print axioms persuasion_odd_region_strict_sufficient
end
end DecisionDispatch
