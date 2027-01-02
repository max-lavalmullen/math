import MathProofs.DecisionDispatchBiasedEvenResidual
import MathProofs.DecisionDispatchPublicBitMarginals
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
def publicBitTailCost (p:ℝ) (s:ℕ) (w t:Bool→I→ℝ):ℝ:=
  ∑ b:Bool,bernProb p b*(∑ i,w b i*(t b i)^(2*s))
def publicBitTailMoment (p:ℝ) (s j:ℕ) (w t:Bool→I→ℝ) (n:ℕ):ℝ:=
  ∑ b:Bool,bernProb p b*biasedTailMoment p s j (w b) (t b) n
def publicBitIIDMoment (p:ℝ) (j n:ℕ):ℝ:=
  ∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x/Real.sqrt (n:ℝ))^j
theorem public_bit_tail_pool (p:ℝ) (s j:ℕ) (w t:Bool→I→ℝ) (n:ℕ):
    publicBitTailMoment p s j w t n =
    biasedTailMoment p s j (fun v:Bool×I=>bernProb p v.1*w v.1 v.2)
      (fun v=>t v.1 v.2) n:=by
  unfold publicBitTailMoment biasedTailMoment
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro b _
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  ring
theorem public_bit_tail_cost_pool (p:ℝ) (s:ℕ) (w t:Bool→I→ℝ):
    publicBitTailCost p s w t =
    ∑ v:Bool×I,bernProb p v.1*w v.1 v.2*(t v.1 v.2)^(2*s):=by
  unfold publicBitTailCost
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro b _
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  ring
theorem public_bit_tail_even_limit (p:ℝ) (s j:ℕ) (hj:j≤2*s)
    (w t:Bool→I→ℝ) (hl:∀ b i,-p≤t b i) (hu:∀ b i,t b i≤1-p):
    Tendsto (publicBitTailMoment p s j w t) atTop
      (𝓝 (if j=2*s then publicBitTailCost p s w t else 0)):=by
  change Tendsto (fun n=>publicBitTailMoment p s j w t n) atTop _
  simp_rw [public_bit_tail_pool,public_bit_tail_cost_pool]
  exact biased_tail_even_limit p s j hj _ _ (fun v=>hl v.1 v.2) (fun v=>hu v.1 v.2)
theorem public_bit_tail_odd_limit (p:ℝ) (hp:0≤p) (hp1:p≤1) (s:ℕ)
    (w t:Bool→I→ℝ) (wn:∀ b i,0≤w b i) (hl:∀ b i,-p≤t b i) (hu:∀ b i,t b i≤1-p)
    (bal:∑ b:Bool,bernProb p b*(∑ i,w b i*(t b i)^(2*s+1))=0):
    Tendsto (publicBitTailMoment p s (2*s+1) w t) atTop (𝓝 0):=by
  have P(b:Bool):0≤bernProb p b:=by cases b <;> simp [bernProb,hp,sub_nonneg.mpr hp1]
  have B:∑ v:Bool×I,bernProb p v.1*w v.1 v.2*(t v.1 v.2)^(2*s+1)=0:=by
    rw [Fintype.sum_prod_type]
    rw [←bal]
    apply sum_congr rfl;intro b _
    rw [mul_sum]
    apply sum_congr rfl;intro i _
    ring
  change Tendsto (fun n=>publicBitTailMoment p s (2*s+1) w t n) atTop _
  simp_rw [public_bit_tail_pool]
  simpa only [if_neg (by omega : 2*s+1≠2*s)] using
    biased_tail_moment_limit p hp hp1 s (2*s+1) le_rfl
      (fun v:Bool×I=>bernProb p v.1*w v.1 v.2) (fun v=>t v.1 v.2)
      (fun v=>mul_nonneg (P v.1) (wn v.1 v.2)) (fun v=>hl v.1 v.2) (fun v=>hu v.1 v.2) B
#print axioms public_bit_tail_pool
#print axioms public_bit_tail_cost_pool
#print axioms public_bit_tail_even_limit
#print axioms public_bit_tail_odd_limit
end
end DecisionDispatch
