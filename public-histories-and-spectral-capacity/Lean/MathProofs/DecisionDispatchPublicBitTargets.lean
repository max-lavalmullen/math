import MathProofs.DecisionDispatchPublicBitCentral
import MathProofs.DecisionDispatchPublicBitTail
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
/-- Through order m-1 each public branch has its own marginal constraints.
For even global order m, the top even moment is pooled; for odd order m+1,
each branch has its own even budget and only the odd moment is pooled. -/
def publicBitResidualTarget (p:ℝ) (s:ℕ) (odd:Bool) (w t:Bool→I→ℝ)
    (b:Bool) (j n:ℕ):ℝ:=
  publicBitIIDMoment p j n-
    (if j<2*s then biasedTailMoment p s j (w b) (t b) n
     else if odd && decide (j=2*s) then biasedTailMoment p s j (w b) (t b) n
     else if j=2*s ∨ odd then publicBitTailMoment p s j w t n else 0)
def publicBitDepletion (p:ℝ) (s:ℕ) (odd:Bool) (w t:Bool→I→ℝ) (b:Bool):ℝ:=
  if odd then ∑ i,w b i*(t b i)^(2*s) else publicBitTailCost p s w t
theorem public_bit_residual_target_limit (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (odd:Bool) (w t:Bool→I→ℝ) (b:Bool) (j:ℕ) (hj:j≤2*s+1)
    (wn:∀ b i,0≤w b i) (hl:∀ b i,-p≤t b i) (hu:∀ b i,t b i≤1-p)
    (bal:odd=true→∑ b:Bool,bernProb p b*(∑ i,w b i*(t b i)^(2*s+1))=0):
    Tendsto (publicBitResidualTarget p s odd w t b j) atTop
    (𝓝 ((Real.sqrt (p*(1-p)))^j*(hermiteWalk (s+1) j 0:ℝ)-
       (if j=2*s then publicBitDepletion p s odd w t b else 0))):=by
  have L:=biased_iid_signed_limit p hp hp1 j (s+1) (by omega) (by omega)
  change Tendsto (publicBitIIDMoment p j) atTop _ at L
  unfold publicBitResidualTarget
  by_cases h:j<2*s
  · simp only [if_pos h,if_neg h.ne]
    have T:=biased_tail_even_limit p s j h.le (w b) (t b) (hl b) (hu b)
    rw [if_neg h.ne] at T
    exact L.sub T
  · simp only [if_neg h]
    by_cases he:j=2*s
    · subst j
      cases odd
      · simpa [publicBitDepletion] using
          L.sub (public_bit_tail_even_limit p s (2*s) le_rfl w t hl hu)
      · simpa [publicBitDepletion] using
          L.sub (biased_tail_even_limit p s (2*s) le_rfl (w b) (t b) (hl b) (hu b))
    · have E:j=2*s+1:=by omega
      subst j
      cases odd
      · simpa using L.sub (tendsto_const_nhds (x:= (0:ℝ)))
      · simpa [show 2*s+1≠2*s by omega] using
          L.sub (public_bit_tail_odd_limit p hp.le hp1.le s w t wn hl hu (bal rfl))
theorem public_bit_positive_central_laws (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (w t:Bool→I→ℝ)
    (wn:∀ b i,0≤w b i) (hl:∀ b i,-p≤t b i) (hu:∀ b i,t b i≤1-p)
    (bal:odd=true→∑ b:Bool,bernProb p b*(∑ i,w b i*(t b i)^(2*s+1))=0)
    (pos:∀ b,0<publicBitDepletion p s odd w t b)
    (cap:∀ b,publicBitDepletion p s odd w t b<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:Bool→ℕ→SignedCenter s→ℝ,∀ᶠ n:ℕ in atTop,∀ b,
      (∀ i,0<a b n i)∧
      (∀ j:Fin (2*s+2),∑ i,a b n i*
        (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/
          Real.sqrt (n:ℝ))^(j:ℕ)=publicBitResidualTarget p s odd w t b (j:ℕ) n):=by
  have H(b:Bool):=public_bit_central_completion p hp hp1 s hs _ (pos b) (cap b)
    (fun n j=>publicBitResidualTarget p s odd w t b (j:ℕ) n)
    (fun j=>public_bit_residual_target_limit p hp hp1 s odd w t b j (by omega) wn hl hu bal)
  choose a A using H
  exact ⟨a,Filter.eventually_all.mpr A⟩
#print axioms public_bit_residual_target_limit
#print axioms public_bit_positive_central_laws
end
end DecisionDispatch
