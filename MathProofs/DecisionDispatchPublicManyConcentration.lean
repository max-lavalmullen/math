import MathProofs.DecisionDispatchPublicManyBalanced
namespace DecisionDispatch
open Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P]
theorem public_many_fair_prior (z:P→Bool):publicManyProb (1/2) z=(1/2:ℝ)^(Fintype.card P):=by
  unfold publicManyProb
  have E(i:P):bernProb (1/2) (z i)=1/2:=by cases z i <;> norm_num [bernProb]
  simp_rw [E,prod_const,card_univ]
theorem public_many_single_history_budget (p B R:ℝ) (hp:0<p) (hp1:p<1) (Bn:0≤B) (Rn:0≤R)
    (z₀:P→Bool) (odd:Bool):
    publicManyRegionClosed p B odd (fun z=>(0,if z=z₀ then R else 0)) ↔
      publicManyProb p z₀*R≤B ∧ (odd=true→∀ i:P,publicManyProb p z₀*R≤B*bernProb p (z₀ i)):=by
  classical
  have E:publicManySelectedEven p (fun z=>(0,if z=z₀ then R else 0))=publicManyProb p z₀*R:=by
    simp [publicManySelectedEven,mul_ite]
  have O:publicManySelectedOdd p (fun z=>(0,if z=z₀ then R else 0))=0:=by simp [publicManySelectedOdd]
  have S(i:P)(b:Bool): publicManySlice i b (fun z=>publicManyProb p z*(if z=z₀ then R else 0))=
      if z₀ i=b then publicManyProb p z₀*R else 0:=by
    unfold publicManySlice
    simp_rw [mul_ite,mul_zero]
    calc
      _=∑ z:P→Bool,if z=z₀ then if z i=b then publicManyProb p z*R else 0 else 0:=by
        apply sum_congr rfl;intro z _;by_cases h:z=z₀ <;> by_cases h2:z i=b <;> simp [h,h2]
      _=_:=by simp
  cases odd
  · simp [publicManyRegionClosed,E]
  · simp only [publicManyRegionClosed,if_true,E,O,zero_div,neg_zero,max_self,add_zero,true_implies]
    simp_rw [S]
    constructor
    · intro h;exact ⟨h.2,fun i=>by simpa using h.1 i (z₀ i)⟩
    · intro h
      refine ⟨fun i b=>?_,h.1⟩
      split
      · next eq=>simpa [eq] using h.2 i
      · exact mul_nonneg Bn (by cases b <;> simp [bernProb,hp.le,sub_nonneg.mpr hp1.le])
theorem public_many_fair_concentration [Nonempty P] (B R:ℝ) (Bn:0≤B) (Rn:0≤R)
    (z₀:P→Bool) (odd:Bool):
    publicManyRegionClosed (1/2) B odd (fun z=>(0,if z=z₀ then R else 0)) ↔
      R≤(if odd then (2:ℝ)^(Fintype.card P-1) else (2:ℝ)^(Fintype.card P))*B:=by
  rw [public_many_single_history_budget (P:=P) _ _ _ (by norm_num) (by norm_num) Bn Rn,public_many_fair_prior]
  have H(i:P):bernProb (1/2) (z₀ i)=1/2:=by cases z₀ i <;> norm_num [bernProb]
  simp_rw [H]
  have pow0:0<(2:ℝ)^Fintype.card P:=by positivity
  have inv:(1/2:ℝ)^Fintype.card P=1/(2:ℝ)^Fintype.card P:=by rw [div_pow,one_pow]
  have A:((1/2:ℝ)^Fintype.card P)*R≤B ↔ R≤(2:ℝ)^Fintype.card P*B:=by
    rw [inv,one_div,inv_mul_eq_div,div_le_iff₀ pow0,mul_comm B]
  have A':((1/2:ℝ)^Fintype.card P)*R≤B*(1/2) ↔ R≤(2:ℝ)^(Fintype.card P-1)*B:=by
    rw [inv,one_div,inv_mul_eq_div,div_le_iff₀ pow0]
    have C:Fintype.card P=(Fintype.card P-1)+1:=by have:=Fintype.card_pos (α:=P);omega
    have E:(2:ℝ)^Fintype.card P=(2:ℝ)^(Fintype.card P-1)*2:=by conv_lhs=>rw [C,pow_succ]
    rw [E];constructor <;> intro h <;> linarith
  rw [A]
  simp_rw [A']
  cases odd
  · simp
  · simp only [if_true,true_implies]
    constructor
    · intro h;exact h.2 (Classical.choice inferInstance)
    · intro h
      refine ⟨?_,fun _=>h⟩
      have C:Fintype.card P=(Fintype.card P-1)+1:=by have:=Fintype.card_pos (α:=P);omega
      have E:(2:ℝ)^Fintype.card P=(2:ℝ)^(Fintype.card P-1)*2:=by conv_lhs=>rw [C,pow_succ]
      rw [E]
      nlinarith [show 0≤(2:ℝ)^(Fintype.card P-1)*B by positivity]
#print axioms public_many_fair_prior
#print axioms public_many_single_history_budget
#print axioms public_many_fair_concentration
end
end DecisionDispatch
