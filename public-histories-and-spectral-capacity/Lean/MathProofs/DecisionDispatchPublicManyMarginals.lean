import MathProofs.DecisionDispatchPublicBitMarginals
namespace DecisionDispatch
open Finset
noncomputable section
variable {P J Ω:Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J] [Fintype Ω]
def publicManyProb (p:ℝ) (z:P→Bool):ℝ:=∏ i,bernProb p (z i)
def publicManyMass (p:ℝ) (μ:(P→Bool)→Ω→ℝ) (v:(P→Bool)×Ω):ℝ:=
  publicManyProb p v.1*μ v.1 v.2
def publicManyFact (F:(P→Bool)→Ω→J→Bool) (v:(P→Bool)×Ω):P⊕J→Bool:=
  Sum.elim v.1 (F v.1 v.2)
/-- Exact public-history marginal restrictions: conditioning is only on
the specified public coordinates, not on every publicly observed bit. -/
theorem public_many_marginal_iff (p:ℝ) (k:ℕ)
    (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→J→Bool):
    biasedMarginal p (publicManyMass p μ) (publicManyFact F) k ↔
    ∀ (S:Finset P) (T:Finset J),S.card+T.card≤k→∀ (y:P→Bool) (a:J→Bool),
      (∑ z:P→Bool,publicManyProb p z*marginalMatch S z y*
          (∑ i,μ z i*marginalMatch T (F z i) a))=
        (∏ i∈S,bernProb p (y i))*(∏ i∈T,bernProb p (a i)):=by
  have E(S:Finset P)(T:Finset J)(y:P→Bool)(a:J→Bool):
      (∑ v:(P→Bool)×Ω,publicManyMass p μ v*
          marginalMatch (S.disjSum T) (publicManyFact F v) (Sum.elim y a))=
        ∑ z:P→Bool,publicManyProb p z*marginalMatch S z y*
          (∑ i,μ z i*marginalMatch T (F z i) a):=by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl;intro z _
    rw [mul_sum]
    apply sum_congr rfl;intro i _
    simp [publicManyMass,marginalMatch,publicManyFact,prod_disjSum]
    ring
  have R(S:Finset P)(T:Finset J)(y:P→Bool)(a:J→Bool):
      (∏ i∈S.disjSum T,bernProb p ((Sum.elim y a) i))=
        (∏ i∈S,bernProb p (y i))*(∏ i∈T,bernProb p (a i)):=by simp [prod_disjSum]
  constructor
  · intro H S T h y a
    rw [←E,←R]
    exact H (S.disjSum T) (by simpa using h) (Sum.elim y a)
  · intro H U hk b
    have Q:=H U.toLeft U.toRight (by rwa [card_toLeft_add_card_toRight])
      (fun i=>b (Sum.inl i)) (fun i=>b (Sum.inr i))
    rw [←E,←R,toLeft_disjSum_toRight] at Q
    have G:Sum.elim (fun i:P=>b (Sum.inl i)) (fun i:J=>b (Sum.inr i))=b:=by
      funext i;cases i <;> rfl
    rwa [G] at Q
#print axioms public_many_marginal_iff
end
end DecisionDispatch
