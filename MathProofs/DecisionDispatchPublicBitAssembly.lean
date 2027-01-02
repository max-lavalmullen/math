import MathProofs.DecisionDispatchPublicBitTargets
import MathProofs.DecisionDispatchBiasedAssembly
import MathProofs.DecisionDispatchBiasedOrbitConverse
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
def publicBitOrder (s:ℕ) (odd:Bool):ℕ:=2*s+(if odd then 1 else 0)
def publicBitCountMoment (p:ℝ) (s j n:ℕ) (a:Bool→ℕ→SignedCenter s→ℝ)
    (w t:Bool→I→ℝ) (b:Bool):ℝ:=
  ∑ i,biasedSignedWeights s (a b) (w b) n i*
    (centeredSum p (biasedSignedFacts p s (t b) n i)/Real.sqrt (n:ℝ))^j
theorem public_bit_count_moment_exact (p:ℝ) (s j n:ℕ) (odd:Bool)
    (a:Bool→ℕ→SignedCenter s→ℝ) (w t:Bool→I→ℝ) (b:Bool)
    (hc:∀ i,biasedSignedCounts p s (t b) n i≤n)
    (E:(∑ i:SignedCenter s,a b n i*
       (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/Real.sqrt (n:ℝ))^j)=
       publicBitResidualTarget p s odd w t b j n):
    publicBitCountMoment p s j n a w t b=
      publicBitResidualTarget p s odd w t b j n+biasedTailMoment p s j (w b) (t b) n:=by
  unfold publicBitCountMoment
  simp_rw [biasedSignedFacts,biased_count_fact_sum p n _ (hc _)]
  rw [Fintype.sum_sum_type]
  change (∑ i:SignedCenter s,a b n i*
    (biasedGridNode p n (Real.sqrt (n:ℝ)*signedSpecNode s (p*(1-p)) i)/Real.sqrt (n:ℝ))^j)+
    biasedTailMoment p s j (w b) (t b) n=_
  rw [E]
theorem public_bit_bern_sum (p:ℝ):∑ b:Bool,bernProb p b=1:=by
  rw [Fintype.sum_bool];simp [bernProb]
theorem public_bit_branch_cancel (p:ℝ) (s j n:ℕ) (odd:Bool)
    (w t:Bool→I→ℝ) (b:Bool) (hj:j<publicBitOrder s odd):
    publicBitResidualTarget p s odd w t b j n+biasedTailMoment p s j (w b) (t b) n=
      publicBitIIDMoment p j n:=by
  cases odd <;> simp [publicBitOrder] at hj
  · simp [publicBitResidualTarget,show j<2*s from by omega]
  · by_cases H:j<2*s
    · simp [publicBitResidualTarget,H]
    · have E:j=2*s:=by omega
      simp [publicBitResidualTarget,E]
theorem public_bit_pool_cancel (p:ℝ) (s j n:ℕ) (odd:Bool)
    (w t:Bool→I→ℝ) (hj:j≤publicBitOrder s odd):
    (∑ b:Bool,bernProb p b*(publicBitResidualTarget p s odd w t b j n+
        biasedTailMoment p s j (w b) (t b) n))=publicBitIIDMoment p j n:=by
  by_cases H:j<publicBitOrder s odd
  · simp_rw [public_bit_branch_cancel p s j n odd w t _ H]
    rw [←sum_mul,public_bit_bern_sum,one_mul]
  · have E:j=publicBitOrder s odd:=by omega
    subst j
    cases odd
    · simp only [publicBitOrder,Bool.false_eq_true,if_false,Nat.add_zero,publicBitResidualTarget,
        lt_self_iff_false,decide_true,Bool.false_and,true_or,if_true]
      simp [publicBitTailMoment,Fintype.sum_bool,bernProb]
      ring
    · simp only [publicBitOrder,if_true,publicBitResidualTarget,
        show ¬2*s+1<2*s by omega,show 2*s+1≠2*s by omega,if_false,
        decide_false,Bool.and_false,or_true]
      simp [publicBitTailMoment,Fintype.sum_bool,bernProb]
      ring
theorem public_bit_exact_count_laws (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (w t:Bool→I→ℝ)
    (wn:∀ b i,0≤w b i) (hl:∀ b i,-p≤t b i) (hu:∀ b i,t b i≤1-p)
    (bal:odd=true→∑ b:Bool,bernProb p b*(∑ i,w b i*(t b i)^(2*s+1))=0)
    (pos:∀ b,0<publicBitDepletion p s odd w t b)
    (cap:∀ b,publicBitDepletion p s odd w t b<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:Bool→ℕ→SignedCenter s→ℝ,∀ᶠ n:ℕ in atTop,
      0<n ∧
      (∀ b i,0≤biasedSignedWeights s (a b) (w b) n i)∧
      (∀ b i,biasedSignedCounts p s (t b) n i≤n)∧
      (∀ b j,j≤publicBitOrder s odd-1→publicBitCountMoment p s j n a w t b=publicBitIIDMoment p j n)∧
      (∀ j,j≤publicBitOrder s odd→∑ b:Bool,bernProb p b*publicBitCountMoment p s j n a w t b=
        publicBitIIDMoment p j n):=by
  obtain ⟨a,A⟩:=public_bit_positive_central_laws p hp hp1 s hs odd w t wn hl hu bal pos cap
  have C:∀ᶠ n:ℕ in atTop,∀ b i,biasedSignedCounts p s (t b) n i≤n:=
    Filter.eventually_all.mpr (fun b=>biased_signed_counts_eventual p hp hp1 s (t b) (hl b) (hu b))
  refine ⟨a,?_⟩
  filter_upwards [A,C,eventually_gt_atTop (0:ℕ)] with n H G hn
  have J:publicBitOrder s odd≤2*s+1:=by cases odd <;> simp [publicBitOrder]
  have K:0<publicBitOrder s odd:=by cases odd <;> simp [publicBitOrder] <;> omega
  have M(b:Bool)(j:ℕ)(hj:j≤publicBitOrder s odd):=
    public_bit_count_moment_exact p s j n odd a w t b (G b) ((H b).2 ⟨j,by omega⟩)
  refine ⟨hn,?_,G,?_,?_⟩
  · intro b i
    cases i with
    | inl i=>exact (H b).1 i |>.le
    | inr i=>exact div_nonneg (wn b i) (by positivity)
  · intro b j hj
    rw [M b j (by omega)]
    exact public_bit_branch_cancel p s j n odd w t b (by omega)
  · intro j hj
    simp_rw [M _ j hj]
    exact public_bit_pool_cancel p s j n odd w t hj
#print axioms public_bit_count_moment_exact
#print axioms public_bit_branch_cancel
#print axioms public_bit_pool_cancel
#print axioms public_bit_exact_count_laws
end
end DecisionDispatch
