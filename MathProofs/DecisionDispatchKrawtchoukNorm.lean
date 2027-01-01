import MathProofs.DecisionDispatchPowerMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
def xorSubset (S T:Finset J):Finset J:=(S\T)∪(T\S)
theorem xor_subset_card (S T:Finset J):(xorSubset S T).card ≤ S.card+T.card:=by
  unfold xorSubset
  exact (card_union_le _ _).trans (Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset))
theorem xor_subset_empty (S T:Finset J):xorSubset S T=∅ ↔ S=T:=by
  constructor
  · intro H
    ext i
    have E:i∉xorSubset S T:=by rw [H];simp
    simp [xorSubset] at E
    tauto
  · intro H;subst T;simp [xorSubset]
theorem walsh_xor_product (S T:Finset J) (x:J→Bool):
    walsh S x*walsh T x=walsh (xorSubset S T) x:=by
  have A:walsh (S\T) x*walsh (S∩T) x=walsh S x:=by
    have H:=prod_sdiff (f:=fun i=>bitSign (x i)) (inter_subset_left : S∩T⊆S)
    have E:S\(S∩T)=S\T:=by ext i;simp <;> tauto
    rwa [E] at H
  have B:walsh (T\S) x*walsh (S∩T) x=walsh T x:=by
    have H:=prod_sdiff (f:=fun i=>bitSign (x i)) (inter_subset_right : S∩T⊆T)
    have E:T\(S∩T)=T\S:=by ext i;simp <;> tauto
    rwa [E] at H
  have D:Disjoint (S\T) (T\S):=by
    rw [disjoint_left];intro i a b
    exact (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  calc
    _ = (walsh (S\T) x*walsh (T\S) x)*(walsh (S∩T) x*walsh (S∩T) x):=by rw [←A,←B];ring
    _ = _ :=by rw [walsh_square,mul_one];exact (prod_union D).symm
theorem low_marginal_walsh_orthogonal (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ) (ps:∑ ω,μ ω=1)
    (M:momentsUniform μ F k) (S T:Finset J) (h:S.card+T.card≤k):
    (∑ ω,μ ω*walsh S (F ω)*walsh T (F ω))=if S=T then 1 else 0:=by
  simp_rw [mul_assoc,walsh_xor_product]
  by_cases E:S=T
  · rw [if_pos E,(xor_subset_empty S T).mpr E]
    simp [walsh,ps]
  · rw [if_neg E]
    exact M _ (nonempty_iff_ne_empty.mpr (fun z=>E ((xor_subset_empty S T).mp z))) ((xor_subset_card S T).trans h)
def levelWalsh (s:ℕ) (x:J→Bool):ℝ:=∑ S∈(univ:Finset J).powersetCard s,walsh S x
/-- The exact Krawtchouk squared norm holds for every law with matching
coordinate marginals through order 2s, without any independence beyond that. -/
theorem level_walsh_norm (μ:Ω→ℝ) (F:Ω→J→Bool) (k s:ℕ) (ps:∑ ω,μ ω=1)
    (M:momentsUniform μ F k) (h:2*s≤k):
    (∑ ω,μ ω*(levelWalsh s (F ω))^2)=(Nat.choose (Fintype.card J) s:ℝ):=by
  let A:Finset (Finset J):=(univ:Finset J).powersetCard s
  have H(S T:Finset J)(hs:S∈A)(ht:T∈A):
      (∑ ω,μ ω*walsh S (F ω)*walsh T (F ω))=if S=T then 1 else 0:=by
    apply low_marginal_walsh_orthogonal μ F k ps M
    have X: S.card=s:=(mem_powersetCard.mp hs).2
    have Y: T.card=s:=(mem_powersetCard.mp ht).2
    omega
  calc
    _ = ∑ ω,∑ S∈A,∑ T∈A,μ ω*walsh S (F ω)*walsh T (F ω):=by
      apply sum_congr rfl;intro ω _
      unfold levelWalsh
      change μ ω*(∑ S∈A,walsh S (F ω))^2=_
      rw [pow_two,sum_mul,mul_sum]
      apply sum_congr rfl;intro S _
      rw [mul_sum,mul_sum]
      apply sum_congr rfl;intro T _;ring
    _ = ∑ S∈A,∑ T∈A,∑ ω,μ ω*walsh S (F ω)*walsh T (F ω):=by
      rw [sum_comm]
      apply sum_congr rfl;intro S _;rw [sum_comm]
    _ = (A.card:ℝ):=by
      calc
        _ = ∑ S∈A,(1:ℝ):=by
          apply sum_congr rfl;intro S hs
          calc
            _=∑ T∈A,if S=T then (1:ℝ) else 0:=sum_congr rfl (fun T ht=>H S T hs ht)
            _=1:=by simp [eq_comm,hs]
        _=_:=by simp
    _ = _ :=by simp [A,card_powersetCard]
#print axioms xor_subset_card
#print axioms xor_subset_empty
#print axioms walsh_xor_product
#print axioms low_marginal_walsh_orthogonal
#print axioms level_walsh_norm
end
end DecisionDispatch
