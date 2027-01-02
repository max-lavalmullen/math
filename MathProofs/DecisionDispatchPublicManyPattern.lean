import MathProofs.DecisionDispatchPublicManyOrbit
import MathProofs.DecisionDispatchPublicManyBalance
namespace DecisionDispatch
open Finset
noncomputable section
variable {P I:Type} [Fintype P] [DecidableEq P] [Fintype I]
theorem public_many_pattern_count_exact (p:ℝ) (s n:ℕ) (odd:Bool) (b:(P→Bool)→ℝ)
    (w t:(P→Bool)→I→ℝ)
    (pool:∑ z,publicManyProb p z*(publicManyTailCost s w t z-b z)=0)
    (slice:odd=true→∀ i v,publicManySlice i v (fun z=>publicManyProb p z*(publicManyTailCost s w t z-b z))=0)
    (S:Finset P) (y:P→Bool) (j:ℕ) (h:S.card+j≤publicBitOrder s odd):
    (∑ z:P→Bool,publicManyProb p z*marginalMatch S z y*
      (publicManyResidualTarget p s odd (publicManyProb p) b w t z j n+
        biasedTailMoment p s j (w z) (t z) n))=
      (∏ i∈S,bernProb p (y i))*publicBitIIDMoment p j n:=by
  have K:publicBitOrder s odd≤2*s+1:=by cases odd <;> simp [publicBitOrder]
  by_cases H:j<2*s
  · simp_rw [public_many_branch_low _ _ _ _ _ _ _ _ _ _ H,←sum_mul,public_many_pattern_mass]
  · by_cases E:j=2*s
    · subst j
      simp_rw [public_many_branch_even]
      have R:(∑ z:P→Bool,publicManyProb p z*marginalMatch S z y*
        (publicBitIIDMoment p (2*s) n+publicManyTailCost s w t z-b z))=
        (∑ z,publicManyProb p z*marginalMatch S z y)*publicBitIIDMoment p (2*s) n+
        ∑ z,publicManyProb p z*marginalMatch S z y*(publicManyTailCost s w t z-b z):=by
        rw [sum_mul,←sum_add_distrib];apply sum_congr rfl;intro z _;ring
      rw [R,public_many_pattern_mass]
      have C:S.card≤1:=by omega
      by_cases H:S=∅
      · subst S;simpa [marginalMatch] using pool
      · have SC:S.card=1:=by have :=card_pos.mpr (nonempty_iff_ne_empty.mpr H);omega
        obtain ⟨i,rfl⟩:=card_eq_one.mp SC
        have O:odd=true:=by cases odd <;> simp [publicBitOrder] at h ⊢
        have T:=slice O i (y i)
        unfold publicManySlice at T
        have U:(∑ z:P→Bool,publicManyProb p z*marginalMatch {i} z y*(publicManyTailCost s w t z-b z))=0:=by
          rw [←T];apply sum_congr rfl;intro z _;by_cases e:z i=y i <;> simp [marginalMatch,e]
        rw [U,add_zero]
    · have J:j=2*s+1:=by omega
      have E0:S.card=0:=by omega
      have O:odd=true:=by cases odd <;> simp [publicBitOrder] at h ⊢ <;> omega
      subst j;subst odd
      have E1:S=∅:=card_eq_zero.mp E0
      subst S
      simpa [marginalMatch] using public_many_pool_odd p s n (publicManyProb p) b w t (public_many_prior_sum p)
#print axioms public_many_pattern_count_exact
end
end DecisionDispatch
