import MathProofs.DecisionDispatchBiasedAssembly
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
/-- Any target sequence converging to a strictly interior depleted Gaussian
moment vector is exactly realizable by positive central grid weights.
Unlike the ordinary residual construction, the target can depend on other
public branches, permitting pooled top-order moment constraints. -/
theorem public_bit_central_completion (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (hs:0<s) (b:ℝ) (hb:0<b)
    (hb1:b<(s.factorial:ℝ)*(p*(1-p))^s)
    (Q:ℕ→Fin (2*s+2)→ℝ)
    (L:∀ j,Tendsto (fun n=>Q n j) atTop
      (𝓝 ((Real.sqrt (p*(1-p)))^(j:ℕ)*(hermiteWalk (s+1) (j:ℕ) 0:ℝ)-
        (if (j:ℕ)=2*s then b else 0)))):
    ∃ a:ℕ→SignedCenter s→ℝ, ∀ᶠ n:ℕ in atTop,
      (∀ i,0<a n i) ∧
      (∀ j:Fin (2*s+2),∑ i,a n i*
        (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/
          Real.sqrt (n:ℝ))^(j:ℕ)=Q n j):=by
  let v:=p*(1-p)
  let B:ℝ:=(s.factorial:ℝ)*v^s
  have vp:0<v:=mul_pos hp (sub_pos.mpr hp1)
  have Bp:0<B:=by unfold B;positivity
  let r:=b/B
  have rp:0<r:=div_pos hb Bp
  have r1:r<1:=(div_lt_one Bp).mpr hb1
  obtain ⟨e,ei⟩:=signed_spec_spanning s hs v vp
  let x(n:ℕ)(i:SignedCenter s):ℝ:=
    biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s v i)/Real.sqrt (n:ℝ)
  let q0(j:Fin (2*s+2)):ℝ:=(Real.sqrt v)^(j:ℕ)*(hermiteWalk (s+1) (j:ℕ) 0:ℝ)-
    (if (j:ℕ)=2*s then b else 0)
  have rb:r*(s.factorial:ℝ)*v^s=b:=by
    change (b/B)*(s.factorial:ℝ)*v^s=b
    rw [mul_assoc,show (s.factorial:ℝ)*v^s=B by rfl,div_mul_cancel₀ _ Bp.ne']
  obtain ⟨a,_,A⟩:=positive_spanning_moment_perturbation e x (signedSpecNode s v) Q q0
    (signedSpecWeight s hs r)
    (fun i=>biased_central_normalized_limit p _ hp hp1) ei L
    (signed_spec_weight_pos s hs r rp r1)
    (fun j=>by rw [signed_spec_moment s hs v r vp.le (j:ℕ) (by omega),rb])
  exact ⟨a,A⟩
#print axioms public_bit_central_completion
end
end DecisionDispatch
