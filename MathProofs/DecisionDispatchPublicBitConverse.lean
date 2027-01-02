import MathProofs.DecisionDispatchPublicBitMarginals
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem public_bit_marginal_pool (p:ℝ) (k:ℕ)
    (μ:Bool→Ω→ℝ) (F:Bool→Ω→J→Bool)
    (M:biasedMarginal p (publicBitMass p μ) (publicBitFact F) k):
    biasedMarginal p (publicBitMass p μ) (fun v=>F v.1 v.2) k:=by
  intro S hs y
  let T:Finset (Unit⊕J):=(∅:Finset Unit).disjSum S
  let z:Unit⊕J→Bool:=Sum.elim (fun _=>false) y
  have C:T.card=S.card:=by simp [T]
  have R:=M T (by rw [C];exact hs) z
  have E(v:Bool×Ω):marginalMatch T (publicBitFact F v) z=marginalMatch S (F v.1 v.2) y:=by
    simp [T,z,marginalMatch,publicBitFact,Finset.prod_disjSum]
  simp_rw [E] at R
  simpa [T,z,Finset.prod_disjSum] using R
theorem public_bit_marginal_branch (p:ℝ) (hp:0<p) (hp1:p<1) (k:ℕ) (hk:0<k)
    (μ:Bool→Ω→ℝ) (F:Bool→Ω→J→Bool)
    (M:biasedMarginal p (publicBitMass p μ) (publicBitFact F) k) (b:Bool):
    biasedMarginal p (μ b) (F b) (k-1):=by
  intro S hs y
  let T:Finset (Unit⊕J):=({()}:Finset Unit).disjSum S
  let z:Unit⊕J→Bool:=Sum.elim (fun _=>b) y
  have C:T.card=1+S.card:=by simp [T]
  have R:=M T (by rw [C];omega) z
  have E(v:Bool×Ω):marginalMatch T (publicBitFact F v) z=
      (if v.1=b then (1:ℝ) else 0)*marginalMatch S (F v.1 v.2) y:=by
    simp [T,z,marginalMatch,publicBitFact,Finset.prod_disjSum]
  simp_rw [E,publicBitMass] at R
  rw [Fintype.sum_prod_type] at R
  have H(c:Bool):
      (∑ a:Ω,bernProb p c*μ c a*((if c=b then (1:ℝ) else 0)*marginalMatch S (F c a) y))=
      bernProb p c*(if c=b then 1 else 0)*(∑ a:Ω,μ c a*marginalMatch S (F c a) y):=by
    rw [mul_sum];apply sum_congr rfl;intro a _;ring
  simp_rw [H] at R
  have P:0<bernProb p b:=by cases b <;> simp [bernProb,hp,sub_pos.mpr hp1]
  apply (mul_left_cancel₀ P.ne')
  rw [Fintype.sum_bool] at R
  cases b <;> simpa [T,z,Finset.prod_disjSum,bernProb] using R
theorem public_bit_marginal_iff (p:ℝ) (hp:0<p) (hp1:p<1) (k:ℕ) (hk:0<k)
    (μ:Bool→Ω→ℝ) (F:Bool→Ω→J→Bool):
    biasedMarginal p (publicBitMass p μ) (publicBitFact F) k ↔
    (∀ b,biasedMarginal p (μ b) (F b) (k-1)) ∧
    biasedMarginal p (publicBitMass p μ) (fun v=>F v.1 v.2) k:=
  ⟨fun M=>⟨public_bit_marginal_branch p hp hp1 k hk μ F M,
     public_bit_marginal_pool p k μ F M⟩,
    fun h=>public_bit_marginal_assembly p k μ F h.1 h.2⟩
#print axioms public_bit_marginal_pool
#print axioms public_bit_marginal_branch
#print axioms public_bit_marginal_iff
end
end DecisionDispatch
