import MathProofs.DecisionDispatchBiasedResidualLaw
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
theorem biased_tail_even_limit (p:ℝ) (s j:ℕ) (hj:j≤2*s)
    (w t:I→ℝ) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p):
    Tendsto (biasedTailMoment p s j w t) atTop
      (𝓝 (if j=2*s then ∑ i,w i*(t i)^(2*s) else 0)):=by
  have T:Tendsto (fun n:ℕ=>∑ i,w i*(biasedMacroNode p (t i) n)^j) atTop (𝓝 (∑ i,w i*(t i)^j)):=by
    exact tendsto_finset_sum univ (fun i _=> ((biased_macro_normalized_limit p (t i) (hl i) (hu i)).pow j).const_mul (w i))
  have H:=(inv_sqrt_nat_zero.pow (2*s-j)).mul T
  by_cases E:j=2*s
  · subst j
    simp only [Nat.sub_self,pow_zero,one_mul,if_true] at H ⊢
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simpa using (biased_tail_moment_low p s (2*s) w t n hn le_rfl).symm
  · rw [if_neg E]
    rw [zero_pow (by omega : 2*s-j≠0),zero_mul] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (biased_tail_moment_low p s j w t n hn hj).symm
theorem biased_residual_even_target_limit (p:ℝ) (hp:0<p) (hp1:p<1) (s j:ℕ) (hj:j≤2*s)
    (w t:I→ℝ) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p):
    Tendsto (biasedResidualTarget p s j w t) atTop
      (𝓝 ((Real.sqrt (p*(1-p)))^j*(hermiteWalk (s+1) j 0:ℝ)-
        (if j=2*s then ∑ i,w i*(t i)^(2*s) else 0))):=
  (biased_iid_signed_limit p hp hp1 j (s+1) (by omega) (by omega)).sub
    (biased_tail_even_limit p s j hj w t hl hu)
/-- For even independence, prescribe only the even-order truncation. The
extra top odd coordinate is artificially fixed at its limiting value to use
the same full-rank signed quadrature perturbation; it has no law constraint. -/
theorem biased_even_residual_law (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (hs:0<s) (w t:I→ℝ) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (hb:0<∑ i,w i*(t i)^(2*s))
    (hb1:∑ i,w i*(t i)^(2*s)<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:ℕ→((Fin s⊕Fin (s+1))⊕Fin (s+2))→ℝ,
      ∀ᶠ n:ℕ in atTop,(∀ i,0<a n i)∧
        (∀ j:ℕ,j≤2*s→∑ i,a n i*
          (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/Real.sqrt (n:ℝ))^j
            =biasedResidualTarget p s j w t n):=by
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
  let q0(j:Fin (2*s+2)):ℝ:=(Real.sqrt v)^(j:ℕ)*(hermiteWalk (s+1) (j:ℕ) 0:ℝ)-
    (if (j:ℕ)=2*s then b else 0)
  let q(n:ℕ)(j:Fin (2*s+2)):=if (j:ℕ)≤2*s then biasedResidualTarget p s (j:ℕ) w t n else q0 j
  have rb:r*(s.factorial:ℝ)*v^s=b:=by
    change (b/B)*(s.factorial:ℝ)*v^s=b
    rw [mul_assoc,show (s.factorial:ℝ)*v^s=B by rfl,div_mul_cancel₀ _ Bp.ne']
  have Q(j:Fin (2*s+2)):Tendsto (fun n=>q n j) atTop (𝓝 (q0 j)):=by
    by_cases H:(j:ℕ)≤2*s
    · simpa only [q,if_pos H,q0,v,b] using biased_residual_even_target_limit p hp hp1 s (j:ℕ) H w t hl hu
    · simpa only [q,if_neg H] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>q0 j) atTop (𝓝 (q0 j)))
  obtain ⟨a,_,A⟩:=positive_spanning_moment_perturbation e x (signedSpecNode s v) q q0
    (signedSpecWeight s hs r)
    (fun i=>biased_central_normalized_limit p _ hp hp1) ei
    Q (signed_spec_weight_pos s hs r rp r1)
    (fun j=>by
      rw [signed_spec_moment s hs v r vp.le (j:ℕ) (by omega),rb])
  refine ⟨a,?_⟩
  filter_upwards [A] with n H
  refine ⟨H.1,?_⟩
  intro j hj
  simpa only [q,if_pos hj,x,v] using H.2 ⟨j,by omega⟩
#print axioms biased_tail_even_limit
#print axioms biased_residual_even_target_limit
#print axioms biased_even_residual_law
end
end DecisionDispatch
