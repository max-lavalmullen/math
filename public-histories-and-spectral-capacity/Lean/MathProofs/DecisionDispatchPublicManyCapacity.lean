import MathProofs.DecisionDispatchPublicManyMarginals
namespace DecisionDispatch
open Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P]
/-- Positive one-coordinate residual budgets with a common total can
always be glued into one positive joint residual array. No condition on
the full public history is required. -/
theorem public_many_capacity_glue (T:ℝ) (Tp:0<T) (d:P→Bool→ℝ)
    (dp:∀ i b,0<d i b) (ds:∀ i,∑ b:Bool,d i b=T):
    ∃ r:(P→Bool)→ℝ,(∀ z,0<r z)∧(∑ z,r z=T)∧
      ∀ i b,(∑ z:P→Bool,if z i=b then r z else 0)=d i b:=by
  let f(i:P)(b:Bool):ℝ:=d i b/T
  have fs(i:P):∑ b:Bool,f i b=1:=by unfold f;rw [←sum_div,ds,div_self Tp.ne']
  let r(z:P→Bool):ℝ:=T*∏ i,f i (z i)
  refine ⟨r,fun z=>mul_pos Tp (prod_pos fun i _=>div_pos (dp i _) Tp),?_,?_⟩
  · unfold r
    rw [←mul_sum,←Fintype.prod_sum]
    simp_rw [fs];simp
  · intro i b
    let g(j:P)(a:Bool):ℝ:=if j=i then (if a=b then f j a else 0) else f j a
    have G(z:P→Bool):(if z i=b then r z else 0)=T*∏ j,g j (z j):=by
      by_cases h:z i=b
      · rw [if_pos h];unfold r
        congr 1
        apply prod_congr rfl;intro j _
        by_cases hji:j=i
        · subst j;simp [g,h]
        · simp [g,hji]
      · rw [if_neg h]
        have Z:g i (z i)=0:=by simp [g,h]
        rw [prod_eq_zero (mem_univ i) Z,mul_zero]
    have gs(j:P):∑ a:Bool,g j a=if j=i then f i b else 1:=by
      by_cases h:j=i
      · subst j;cases b <;> simp [g,Fintype.sum_bool]
      · simpa [g,h] using fs j
    simp_rw [G]
    rw [←mul_sum,←Fintype.prod_sum]
    simp_rw [gs]
    rw [prod_eq_single i]
    · simp only [if_true,f];field_simp [Tp.ne']
    · intro j _ h; simp [h]
    · simp
#print axioms public_many_capacity_glue
end
end DecisionDispatch
