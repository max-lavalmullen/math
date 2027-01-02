import MathProofs.DecisionDispatchPublicManyCentral
import MathProofs.DecisionDispatchPublicBitTail
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {Z I:Type} [Fintype Z] [Fintype I]
def publicManyTailCost (s:ℕ) (w t:Z→I→ℝ) (z:Z):ℝ:=∑ i,w z i*(t z i)^(2*s)
def publicManyTailMoment (p:ℝ) (s j:ℕ) (π:Z→ℝ) (w t:Z→I→ℝ) (n:ℕ):ℝ:=
  ∑ z,π z*biasedTailMoment p s j (w z) (t z) n
theorem public_many_tail_pool (p:ℝ) (s j:ℕ) (π:Z→ℝ) (w t:Z→I→ℝ) (n:ℕ):
    publicManyTailMoment p s j π w t n =
    biasedTailMoment p s j (fun v:Z×I=>π v.1*w v.1 v.2) (fun v=>t v.1 v.2) n:=by
  unfold publicManyTailMoment biasedTailMoment
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro z _;rw [mul_sum]
  apply sum_congr rfl;intro i _;ring
theorem public_many_tail_odd_limit (p:ℝ) (hp:0≤p) (hp1:p≤1) (s:ℕ)
    (π:Z→ℝ) (pn:∀ z,0≤π z)
    (w t:Z→I→ℝ) (wn:∀ z i,0≤w z i) (hl:∀ z i,-p≤t z i) (hu:∀ z i,t z i≤1-p)
    (bal:∑ z,π z*(∑ i,w z i*(t z i)^(2*s+1))=0):
    Tendsto (publicManyTailMoment p s (2*s+1) π w t) atTop (𝓝 0):=by
  have B:∑ v:Z×I,π v.1*w v.1 v.2*(t v.1 v.2)^(2*s+1)=0:=by
    rw [Fintype.sum_prod_type,←bal]
    apply sum_congr rfl;intro z _;rw [mul_sum]
    apply sum_congr rfl;intro i _;ring
  change Tendsto (fun n=>publicManyTailMoment p s (2*s+1) π w t n) atTop _
  simp_rw [public_many_tail_pool]
  simpa only [if_neg (by omega : 2*s+1≠2*s)] using
    biased_tail_moment_limit p hp hp1 s (2*s+1) le_rfl
      (fun v:Z×I=>π v.1*w v.1 v.2) (fun v=>t v.1 v.2)
      (fun v=>mul_nonneg (pn v.1) (wn v.1 v.2)) (fun v=>hl v.1 v.2) (fun v=>hu v.1 v.2) B
/-- Branch-specific central deficit B-r/π is allowed to be negative.
Exact target matches every lower moment in every full branch, the top
even moment up to a prescribed zero-marginal shift, and the odd pooled
moment. -/
def publicManyResidualTarget (p:ℝ) (s:ℕ) (odd:Bool) (π b:Z→ℝ) (w t:Z→I→ℝ)
    (z:Z) (j n:ℕ):ℝ:=
  publicBitIIDMoment p j n-
    (if j<2*s then biasedTailMoment p s j (w z) (t z) n
     else if j=2*s then biasedTailMoment p s j (w z) (t z) n+b z-publicManyTailCost s w t z
     else if odd then publicManyTailMoment p s j π w t n else 0)
theorem public_many_residual_target_limit (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (odd:Bool) (π b:Z→ℝ) (pn:∀ z,0≤π z) (w t:Z→I→ℝ) (z:Z) (j:ℕ) (hj:j≤2*s+1)
    (wn:∀ z i,0≤w z i) (hl:∀ z i,-p≤t z i) (hu:∀ z i,t z i≤1-p)
    (bal:odd=true→∑ z,π z*(∑ i,w z i*(t z i)^(2*s+1))=0):
    Tendsto (publicManyResidualTarget p s odd π b w t z j) atTop
    (𝓝 ((Real.sqrt (p*(1-p)))^j*(hermiteWalk (s+1) j 0:ℝ)-
      (if j=2*s then b z else 0))):=by
  have L:=biased_iid_signed_limit p hp hp1 j (s+1) (by omega) (by omega)
  change Tendsto (publicBitIIDMoment p j) atTop _ at L
  unfold publicManyResidualTarget
  by_cases h:j<2*s
  · simp only [if_pos h,if_neg h.ne]
    have T:=biased_tail_even_limit p s j h.le (w z) (t z) (hl z) (hu z)
    rw [if_neg h.ne] at T
    exact L.sub T
  · simp only [if_neg h]
    by_cases e:j=2*s
    · subst j
      have T:=biased_tail_even_limit p s (2*s) le_rfl (w z) (t z) (hl z) (hu z)
      simp only [if_true] at T ⊢
      have T':Tendsto (fun n=>biasedTailMoment p s (2*s) (w z) (t z) n+b z-publicManyTailCost s w t z) atTop (𝓝 (b z)):=by
        have V:=(T.add (tendsto_const_nhds (x:=b z))).sub (tendsto_const_nhds (x:=publicManyTailCost s w t z))
        convert V using 1
        unfold publicManyTailCost;congr 1;ring
      exact L.sub T'
    · simp only [if_neg e]
      have H:j=2*s+1:=by omega
      subst j
      cases odd
      · simpa using L.sub (tendsto_const_nhds (x:=(0:ℝ)))
      · simpa using L.sub (public_many_tail_odd_limit p hp.le hp1.le s π pn w t wn hl hu (bal rfl))
theorem public_many_positive_central_laws (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (π b:Z→ℝ) (pn:∀ z,0≤π z) (w t:Z→I→ℝ)
    (wn:∀ z i,0≤w z i) (hl:∀ z i,-p≤t z i) (hu:∀ z i,t z i≤1-p)
    (bal:odd=true→∑ z,π z*(∑ i,w z i*(t z i)^(2*s+1))=0)
    (cap:∀ z,b z<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ x:Z→SignedCenter s⊕Bool→ℝ,∃ a:Z→ℕ→SignedCenter s⊕Bool→ℝ,
      ∀ᶠ n:ℕ in atTop,∀ z,(∀ i,0<a z n i)∧
        ∀ j:Fin (2*s+2),∑ i,a z n i*
          (biasedGridNode p n (Real.sqrt (n:ℝ)*x z i)/Real.sqrt (n:ℝ))^(j:ℕ)=
            publicManyResidualTarget p s odd π b w t z j n:=by
  have H(z:Z):=public_many_central_completion p hp hp1 s hs (b z) (cap z)
    (fun n j=>publicManyResidualTarget p s odd π b w t z j n)
    (fun j=>public_many_residual_target_limit p hp hp1 s odd π b pn w t z j (by omega) wn hl hu bal)
  choose x a A using H
  exact ⟨x,a,Filter.eventually_all.mpr A⟩
#print axioms public_many_tail_pool
#print axioms public_many_tail_odd_limit
#print axioms public_many_residual_target_limit
#print axioms public_many_positive_central_laws
end
end DecisionDispatch
