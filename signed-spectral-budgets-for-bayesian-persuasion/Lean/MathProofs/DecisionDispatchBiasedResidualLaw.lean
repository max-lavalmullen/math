import MathProofs.DecisionDispatchBiasedTailResidual
import MathProofs.DecisionDispatchSignedSpanning
import MathProofs.DecisionDispatchRectangularPerturbation
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
/-- Actual signed grid residual has strictly positive weights and
exact moments up to 2s+1. The full-rank subset allows coincident
surplus spectral nodes, rather than assuming all roots disjoint. -/
theorem biased_signed_residual_law (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (hs:0<s) (w t:I→ℝ) (wn:∀ i,0≤w i) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (balance:∑ i,w i*(t i)^(2*s+1)=0)
    (hb:0<∑ i,w i*(t i)^(2*s))
    (hb1:∑ i,w i*(t i)^(2*s)<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:ℕ→((Fin s⊕Fin (s+1))⊕Fin (s+2))→ℝ,
      ∀ᶠ n:ℕ in atTop,(∀ i,0<a n i)∧
        (∀ j:Fin (2*s+2),∑ i,a n i*
          (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/Real.sqrt (n:ℝ))^(j:ℕ)
            =biasedResidualTarget p s (j:ℕ) w t n):=by
  let v:=p*(1-p)
  let b:=∑ i,w i*(t i)^(2*s)
  let B:ℝ:=(s.factorial:ℝ)*v^s
  have vp:0<v:=mul_pos hp (sub_pos.mpr hp1)
  have Bp:0<B:=by unfold B;positivity
  let r:=b/B
  have rp:0<r:=div_pos hb Bp
  have r1:r<1:=(div_lt_one Bp).mpr hb1
  obtain ⟨e,ei⟩:=signed_spec_spanning s hs v vp
  let x(n:ℕ)(i:((Fin s⊕Fin (s+1))⊕Fin (s+2))):ℝ:=
    biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s v i)/Real.sqrt (n:ℝ)
  let q(n:ℕ)(j:Fin (2*s+2)):=biasedResidualTarget p s (j:ℕ) w t n
  let q0(j:Fin (2*s+2)):ℝ:=(Real.sqrt v)^(j:ℕ)*(hermiteWalk (s+1) (j:ℕ) 0:ℝ)-
    (if (j:ℕ)=2*s then b else 0)
  have rb:r*(s.factorial:ℝ)*v^s=b:=by
    change (b/B)*(s.factorial:ℝ)*v^s=b
    rw [mul_assoc,show (s.factorial:ℝ)*v^s=B by rfl,div_mul_cancel₀ _ Bp.ne']
  obtain ⟨a,_,A⟩:=positive_spanning_moment_perturbation e x (signedSpecNode s v) q q0
    (signedSpecWeight s hs r)
    (fun i=>biased_central_normalized_limit p _ hp hp1) ei
    (fun j=>biased_residual_target_limit p hp hp1 s (j:ℕ) (by omega) w t wn hl hu balance)
    (signed_spec_weight_pos s hs r rp r1)
    (fun j=>by
      rw [signed_spec_moment s hs v r vp.le (j:ℕ) (by omega),rb])
  exact ⟨a,A⟩
#print axioms biased_signed_residual_law
end
end DecisionDispatch
