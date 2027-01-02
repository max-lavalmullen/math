import MathProofs.DecisionDispatchMarginals
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
def bernBit (x:Bool):ℝ:=if x then 1 else 0
def centeredBit (p:ℝ) (x:Bool):ℝ:=bernBit x-p
def bernProb (p:ℝ) (x:Bool):ℝ:=if x then p else 1-p
def centeredProduct (p:ℝ) (S:Finset J) (x:J→Bool):ℝ:=∏ i∈S,centeredBit p (x i)
def biasedMoments (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ):Prop:=
  ∀ S:Finset J,S.Nonempty→S.card≤k→∑ ω,μ ω*centeredProduct p S (F ω)=0
def biasedMarginal (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ):Prop:=
  ∀ S:Finset J,S.card≤k→∀ y:J→Bool,
    ∑ ω,μ ω*marginalMatch S (F ω) y=∏ i∈S,bernProb p (y i)
theorem centered_bit_quadratic (p:ℝ) (x:Bool):
    centeredBit p x^2=(1-2*p)*centeredBit p x+p*(1-p):=by
  cases x <;> simp [centeredBit,bernBit] <;> ring
theorem bern_match_affine (p:ℝ) (x y:Bool):
    (if x=y then (1:ℝ) else 0)=bitSign y*centeredBit p x+bernProb p y:=by
  cases x <;> cases y <;> simp [centeredBit,bernBit,bernProb,bitSign] <;> ring
/-- Centered multilinear moments and biased pattern marginals are equivalent.
Forward direction expands each pattern as an affine polynomial. -/
theorem biased_moments_imply_marginal (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (ms:∑ ω,μ ω=1) (M:biasedMoments p μ F k):biasedMarginal p μ F k:=by
  intro S hk y
  have E(ω:Ω):marginalMatch S (F ω) y=
      ∑ T∈S.powerset,((∏ i∈T,bitSign (y i))*(∏ i∈S\T,bernProb p (y i)))*centeredProduct p T (F ω):=by
    unfold marginalMatch
    simp_rw [bern_match_affine p]
    rw [prod_add]
    apply sum_congr rfl;intro T hT
    unfold centeredProduct
    rw [prod_mul_distrib]
    ring
  simp_rw [E,mul_sum]
  rw [sum_comm]
  have H(T:Finset J): (∑ ω,μ ω*(((∏ i∈T,bitSign (y i))*(∏ i∈S\T,bernProb p (y i)))*centeredProduct p T (F ω)))=
      ((∏ i∈T,bitSign (y i))*(∏ i∈S\T,bernProb p (y i)))*(∑ ω,μ ω*centeredProduct p T (F ω)):=by
    rw [mul_sum];apply sum_congr rfl;intro ω _;ring
  simp_rw [H]
  rw [sum_eq_single ∅]
  · simp [centeredProduct,ms]
  · intro T hT hne
    rw [M T (nonempty_iff_ne_empty.mpr hne) ((card_le_card (mem_powerset.mp hT)).trans hk),mul_zero]
  · simp
theorem biased_marginal_positive_moment (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (M:biasedMarginal p μ F k) (S:Finset J) (hs:S.card≤k):
    (∑ ω,μ ω*(∏ i∈S,bernBit (F ω i)))=p^S.card:=by
  have E(ω:Ω): (∏ i∈S,bernBit (F ω i))=marginalMatch S (F ω) (fun _=>true):=by
    unfold marginalMatch bernBit
    apply prod_congr rfl;intro i hi;cases F ω i <;> simp
  simp_rw [E]
  simpa [bernProb] using M S hs (fun _=>true)
/-- Reverse direction via positive subset moments and centered expansion. -/
theorem biased_marginal_implies_moments (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (M:biasedMarginal p μ F k):biasedMoments p μ F k:=by
  intro S hn hs
  have E(ω:Ω):centeredProduct p S (F ω)=
      ∑ T∈S.powerset,(∏ i∈T,bernBit (F ω i))*(-p)^(S\T).card:=by
    unfold centeredProduct centeredBit
    simp_rw [sub_eq_add_neg]
    rw [prod_add];simp
  simp_rw [E,mul_sum]
  rw [sum_comm]
  have H(T:Finset J):(∑ ω,μ ω*((∏ i∈T,bernBit (F ω i))*(-p)^(S\T).card))=
      (∑ ω,μ ω*(∏ i∈T,bernBit (F ω i)))*(-p)^(S\T).card:=by
    rw [sum_mul];apply sum_congr rfl;intro ω _;ring
  simp_rw [H]
  calc
    _=∑ T∈S.powerset,p^T.card*(-p)^(S\T).card:=by
      apply sum_congr rfl;intro T hT
      rw [biased_marginal_positive_moment p μ F k M T ((card_le_card (mem_powerset.mp hT)).trans hs)]
    _=∏ i∈S,(p+(-p)):=by rw [prod_add];simp
    _=0:=by simp [hn.ne_empty]
#print axioms centered_bit_quadratic
#print axioms bern_match_affine
#print axioms biased_moments_imply_marginal
#print axioms biased_marginal_positive_moment
#print axioms biased_marginal_implies_moments
end
end DecisionDispatch
