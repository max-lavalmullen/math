import MathProofs.DecisionDispatchBiasedMarginals
import Mathlib.Data.Finset.Sum
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
def publicBitMass (p:ℝ) (μ:Bool→Ω→ℝ) (v:Bool×Ω):ℝ:=
  bernProb p v.1*μ v.1 v.2
def publicBitFact (F:Bool→Ω→J→Bool) (v:Bool×Ω):Unit⊕J→Bool:=
  Sum.elim (fun _=>v.1) (F v.1 v.2)
/-- The bit is a genuine additional coordinate. Joint order k is exactly
branch order k-1 together with pooled order k on all other coordinates.
This implication uses no symmetry or asymptotic independence. -/
theorem public_bit_marginal_assembly (p:ℝ) (k:ℕ)
    (μ:Bool→Ω→ℝ) (F:Bool→Ω→J→Bool)
    (branch:∀ b,biasedMarginal p (μ b) (F b) (k-1))
    (pool:biasedMarginal p (publicBitMass p μ) (fun v=>F v.1 v.2) k):
    biasedMarginal p (publicBitMass p μ) (publicBitFact F) k:=by
  intro S hk y
  let T:=S.toRight
  let z:J→Bool:=fun i=>y (Sum.inr i)
  have hcard:T.card≤k:= (Finset.card_toRight_le).trans hk
  have E(v:Bool×Ω):
    marginalMatch S (publicBitFact F v) y =
      (∏ i∈S.toLeft, (if v.1=y (Sum.inl i) then (1:ℝ) else 0))*
      marginalMatch T (F v.1 v.2) z :=by
    unfold marginalMatch publicBitFact T z
    conv_lhs => rw [←Finset.toLeft_disjSum_toRight (u:=S),Finset.prod_disjSum]
    rfl
  have R:(∏ i∈S,bernProb p (y i))=
    (∏ i∈S.toLeft,bernProb p (y (Sum.inl i)))*
    (∏ i∈T,bernProb p (z i)):=by
    conv_lhs => rw [←Finset.toLeft_disjSum_toRight (u:=S),Finset.prod_disjSum]
  rw [R]
  simp_rw [E]
  by_cases H: S.toLeft=∅
  · simpa [H] using pool T hcard z
  · have U:S.toLeft={ () }:=by
      ext i;cases i
      have N:S.toLeft.Nonempty:=Finset.nonempty_iff_ne_empty.mpr H
      obtain ⟨i,hi⟩:=N
      cases i
      simp [hi]
    have C:=Finset.card_toLeft_add_card_toRight (u:=S)
    rw [U,card_singleton] at C
    have K:T.card≤k-1:=by dsimp [T];omega
    rw [U,prod_singleton]
    simp_rw [prod_singleton,publicBitMass]
    rw [Fintype.sum_prod_type]
    have Z(b:Bool):
      (∑ a:Ω,bernProb p b*μ b a*((if b=y (Sum.inl ()) then (1:ℝ) else 0)*
        marginalMatch T (F b a) z))=
      bernProb p b*(if b=y (Sum.inl ()) then 1 else 0)*
        (∏ i∈T,bernProb p (z i)):=by
      rw [←branch b T K z,mul_sum]
      apply sum_congr rfl
      intro a ha
      ring
    simp_rw [Z]
    rw [Fintype.sum_bool]
    cases y (Sum.inl ()) <;> simp
#print axioms public_bit_marginal_assembly
end
end DecisionDispatch
