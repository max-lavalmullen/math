import MathProofs.DecisionDispatchPublicManyPrior
namespace DecisionDispatch
open Finset
noncomputable section
variable {P J Ω:Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J] [Fintype Ω]
def publicManyConditionalMass (p:ℝ) (μ:(P→Bool)→Ω→ℝ) (i:P) (b:Bool) (v:(P→Bool)×Ω):ℝ:=
  if v.1 i=b then publicManyMass p μ v/bernProb p b else 0
theorem public_many_marginal_pool (p:ℝ) (k:ℕ) (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→J→Bool)
    (M:biasedMarginal p (publicManyMass p μ) (publicManyFact F) k):
    biasedMarginal p (publicManyMass p μ) (fun v=>F v.1 v.2) k:=by
  intro T h a
  have H:=(public_many_marginal_iff p k μ F).mp M ∅ T (by simpa using h) (fun _=>false) a
  rw [Fintype.sum_prod_type]
  calc
    _=∑ z:P→Bool,publicManyProb p z*(∑ i,μ z i*marginalMatch T (F z i) a):=by
      apply sum_congr rfl;intro z _;rw [mul_sum]
      apply sum_congr rfl;intro i _;unfold publicManyMass;ring
    _=_:=by simpa [marginalMatch] using H
theorem public_many_marginal_coordinate (p:ℝ) (hp:0<p) (hp1:p<1) (k:ℕ)
    (i:P) (b:Bool) (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→J→Bool)
    (M:biasedMarginal p (publicManyMass p μ) (publicManyFact F) (k+1)):
    biasedMarginal p (publicManyConditionalMass p μ i b) (fun v=>F v.1 v.2) k:=by
  intro T h a
  have H:=(public_many_marginal_iff p (k+1) μ F).mp M {i} T (by simp;omega) (fun _=>b) a
  have pp:0<bernProb p b:=by cases b <;> simp [bernProb,hp,sub_pos.mpr hp1]
  apply mul_left_cancel₀ pp.ne'
  rw [Fintype.sum_prod_type,mul_sum]
  calc
    _=∑ z:P→Bool,publicManyProb p z*marginalMatch {i} z (fun _=>b)*
        (∑ j,μ z j*marginalMatch T (F z j) a):=by
      apply sum_congr rfl;intro z _
      rw [mul_sum,mul_sum]
      apply sum_congr rfl;intro j _
      unfold publicManyConditionalMass publicManyMass
      by_cases E:z i=b <;> simp [marginalMatch,E] <;> field_simp [pp.ne'] <;> ring
    _=_:=by simpa using H
#print axioms public_many_marginal_pool
#print axioms public_many_marginal_coordinate
end
end DecisionDispatch
