import MathProofs.DecisionDispatchPublicManyRegionDual
import MathProofs.DecisionDispatchPublicManyUpper
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J]
theorem public_many_region_dual (p B:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (mass y:(P→Bool)→J→ℝ)
    (yl:∀ b j,-p≤y b j) (yu:∀ b j,y b j≤1-p)
    (bad:¬∃ x:(P→Bool)→ℝ×ℝ,(∀ b,x b∈persuasionJoint p (1-p) (2*s) (mass b) (y b))∧
      publicManyRegionClosed p B true x):
    ∃ C D:ℝ,∃ γ:P×Bool→ℝ,(∀ b,0≤γ b)∧(∀ t,-p≤t→t≤1-p→0≤C+D*t)∧
      ∀ x:(P→Bool)→ℝ×ℝ,(∀ b,x b∈persuasionJoint p (1-p) (2*s) (mass b) (y b))→
      ((C+∑ u:P×Bool,bernProb p u.2*γ u)*B)<
        ∑ b:P→Bool,publicManyProb p b*((C+publicManyPrice γ b)*(x b).2+D*(x b).1):=by
  let K:Set ((P→Bool)→ℝ×ℝ):={x|∀ b,x b∈persuasionJoint p (1-p) (2*s) (mass b) (y b)}
  have Props(b:P→Bool):=persuasion_joint_properties p (1-p) (2*s) (mass b) (y b) hp.le (sub_nonneg.mpr hp1.le) (yl b) (yu b)
  have KK:IsCompact K:=isCompact_pi_infinite (fun b=>(Props b).1)
  have KC:Convex ℝ K:=by intro x hx y hy a b an bn ab i;exact (Props i).2.1 (hx i) (hy i) an bn ab
  obtain ⟨f,F⟩:=public_many_constraint_linear (P:=P) p
  have fc:Continuous f:=f.continuous_of_finiteDimensional
  have dis:Disjoint (publicBitBudgetBox B) (f '' K):=by
    rw [Set.disjoint_left];intro z hz H
    obtain ⟨x,hx,rfl⟩:=H
    apply bad
    exact ⟨x,hx,(public_many_constraint_iff p B hp hp1 x).mp (by rw [←F];exact hz)⟩
  obtain ⟨lam,lamn,S⟩:=public_bit_budget_box_dual B (f '' K) (KC.linear_image f) (KK.image fc) dis
  let a:=lam (Sum.inr true)
  let d:=lam (Sum.inr false)
  let C:=a+d
  let D:=a/p-d/(1-p)
  let γ(u:P×Bool):=lam (Sum.inl u)/bernProb p u.2
  have pp(b:Bool):0<bernProb p b:=by cases b <;> simp [bernProb,hp,sub_pos.mpr hp1]
  have E(u:P×Bool):bernProb p u.2*γ u=lam (Sum.inl u):=by unfold γ;field_simp [(pp u.2).ne'] <;> ring
  refine ⟨C,D,γ,fun b=>div_nonneg (lamn _) (pp b.2).le,?_,?_⟩
  · intro t tl tu
    have A:0≤1+t/p:=by have H:=div_le_div_of_nonneg_right tl hp.le;rw [neg_div,div_self hp.ne'] at H;linarith
    have G:0≤1-t/(1-p):=by have H:=div_le_div_of_nonneg_right tu (sub_nonneg.mpr hp1.le);rw [div_self (sub_pos.mpr hp1).ne'] at H;linarith
    have H:0≤a*(1+t/p)+d*(1-t/(1-p)):=add_nonneg (mul_nonneg (lamn _) A) (mul_nonneg (lamn _) G)
    convert H using 1 <;> unfold C D <;> ring
  · intro x hx
    have T:=S (f x) ⟨x,hx,rfl⟩
    rw [F] at T
    have L:B*(∑ i,lam i)=(C+∑ u:P×Bool,bernProb p u.2*γ u)*B:=by
      rw [Fintype.sum_sum_type];simp_rw [E];unfold C a d;simp [Fintype.sum_bool];ring
    have R:(∑ i,lam i*publicManyConstraintMap p x i)=
        ∑ z,publicManyProb p z*((C+publicManyPrice γ z)*(x z).2+D*(x z).1):=by
      rw [Fintype.sum_sum_type]
      simp only [publicManyConstraintMap,Sum.elim_inl,Sum.elim_inr]
      have R0:(∑ u:P×Bool,lam (Sum.inl u)*(publicManySlice u.1 u.2 (fun z=>publicManyProb p z*(x z).2)/bernProb p u.2))=
        ∑ z,publicManyProb p z*(x z).2*publicManyPrice γ z:=by
        simp_rw [←E]
        have Q(u:P×Bool):bernProb p u.2*γ u*(publicManySlice u.1 u.2 (fun z=>publicManyProb p z*(x z).2)/bernProb p u.2)=
          γ u*publicManySlice u.1 u.2 (fun z=>publicManyProb p z*(x z).2):=by field_simp [(pp u.2).ne'] <;> ring
        simp_rw [Q,publicManySlice,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl;intro z _
        rw [public_many_sum_price]
        apply sum_congr rfl;intro u _;by_cases H:z u.1=u.2 <;> simp [H] <;> ring
      rw [R0,Fintype.sum_bool]
      unfold publicManySelectedEven publicManySelectedOdd C D a d
      simp only [if_true,if_false]
      simp only [Bool.false_eq_true, if_false]
      have E1:(lam (Sum.inr true)*(∑ z,publicManyProb p z*(x z).2+(∑ z,publicManyProb p z*(x z).1)/p))=
        ∑ z,lam (Sum.inr true)*(publicManyProb p z*(x z).2+publicManyProb p z*(x z).1/p):=by
        rw [mul_add,div_eq_mul_inv,mul_sum,Finset.sum_mul,mul_sum,←sum_add_distrib]
        apply sum_congr rfl;intro z _;ring
      have E2:(lam (Sum.inr false)*(∑ z,publicManyProb p z*(x z).2+ -(∑ z,publicManyProb p z*(x z).1)/(1-p)))=
        ∑ z,lam (Sum.inr false)*(publicManyProb p z*(x z).2- publicManyProb p z*(x z).1/(1-p)):=by
        rw [mul_add,neg_div,div_eq_mul_inv,mul_neg,mul_sum,Finset.sum_mul,mul_sum,←sub_eq_add_neg,←sum_sub_distrib]
        apply sum_congr rfl;intro z _;ring
      rw [E1,E2,←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl;intro z _;ring
    rwa [L,R] at T
#print axioms public_many_region_dual

end
end DecisionDispatch
