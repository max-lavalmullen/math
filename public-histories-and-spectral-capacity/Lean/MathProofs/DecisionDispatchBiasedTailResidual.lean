import MathProofs.DecisionDispatchBiasedTailCancellation
import MathProofs.DecisionDispatchBiasedIIDWalk
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
def biasedTailMoment (p:ℝ) (s j:ℕ) (w t:I→ℝ) (n:ℕ):ℝ:=
  ∑ i,w i/(n:ℝ)^s*(biasedGridNode p n ((n:ℝ)*t i)/Real.sqrt (n:ℝ))^j
theorem biased_tail_moment_low (p:ℝ) (s j:ℕ) (w t:I→ℝ) (n:ℕ) (hn:0<n) (hj:j≤2*s):
    biasedTailMoment p s j w t n=(1/Real.sqrt (n:ℝ))^(2*s-j)*
      (∑ i,w i*(biasedMacroNode p (t i) n)^j):=by
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have R:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr N
  unfold biasedTailMoment
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  unfold biasedMacroNode
  have hR:=Real.sq_sqrt N.le
  generalize biasedGridNode p n ((n:ℝ)*t i)=z
  generalize Real.sqrt (n:ℝ)=r at R hR ⊢
  rw [←hR,←pow_mul]
  have E:(2*s:ℕ)=j+(2*s-j):=by omega
  rw [show 2*s=j+(2*s-j) by omega,pow_add]
  field_simp [R.ne']
  ring_nf
  simp
theorem biased_tail_moment_odd (p:ℝ) (s:ℕ) (w t:I→ℝ) (n:ℕ) (hn:0<n):
    biasedTailMoment p s (2*s+1) w t n=Real.sqrt (n:ℝ)*(∑ i,w i*(biasedMacroNode p (t i) n)^(2*s+1)):=by
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have R:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr N
  unfold biasedTailMoment
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  unfold biasedMacroNode
  have hR:=Real.sq_sqrt N.le
  generalize biasedGridNode p n ((n:ℝ)*t i)=z
  generalize Real.sqrt (n:ℝ)=r at R hR ⊢
  rw [←hR,←pow_mul]
  field_simp [R.ne']
  ring
theorem biased_tail_moment_limit (p:ℝ) (hp:0≤p) (hp1:p≤1)
    (s j:ℕ) (hj:j≤2*s+1) (w t:I→ℝ) (wn:∀ i,0≤w i) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (balance:∑ i,w i*(t i)^(2*s+1)=0):
    Tendsto (biasedTailMoment p s j w t) atTop (𝓝 (if j=2*s then ∑ i,w i*(t i)^(2*s) else 0)):=by
  by_cases h:j≤2*s
  · have T:Tendsto (fun n:ℕ=>∑ i,w i*(biasedMacroNode p (t i) n)^j) atTop (𝓝 (∑ i,w i*(t i)^j)):=by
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
      exact (biased_tail_moment_low p s j w t n hn h).symm
  · have E:j=2*s+1:=by omega
    subst j
    rw [if_neg (by omega)]
    apply (biased_odd_tail_cancellation p hp hp1 w t wn hl hu (2*s+1) balance).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (biased_tail_moment_odd p s w t n hn).symm
def biasedResidualTarget (p:ℝ) (s j:ℕ) (w t:I→ℝ) (n:ℕ):ℝ:=
  (∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x/Real.sqrt (n:ℝ))^j)-
    biasedTailMoment p s j w t n
theorem biased_residual_target_limit (p:ℝ) (hp:0<p) (hp1:p<1) (s j:ℕ) (hj:j≤2*s+1)
    (w t:I→ℝ) (wn:∀ i,0≤w i) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (balance:∑ i,w i*(t i)^(2*s+1)=0):
    Tendsto (biasedResidualTarget p s j w t) atTop
      (𝓝 ((Real.sqrt (p*(1-p)))^j*(hermiteWalk (s+1) j 0:ℝ)-
        (if j=2*s then ∑ i,w i*(t i)^(2*s) else 0))):=
  (biased_iid_signed_limit p hp hp1 j (s+1) (by omega) (by omega)).sub
    (biased_tail_moment_limit p hp.le hp1.le s j hj w t wn hl hu balance)
#print axioms biased_tail_moment_low
#print axioms biased_tail_moment_odd
#print axioms biased_tail_moment_limit
#print axioms biased_residual_target_limit
end
end DecisionDispatch
