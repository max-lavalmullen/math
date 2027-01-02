import MathProofs.DecisionDispatchPublicManyRegion
import MathProofs.DecisionDispatchPublicManyConverse
import MathProofs.DecisionDispatchPublicBitBoxDual
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J]
def publicManyConstraintMap (p:ℝ) (x:(P→Bool)→ℝ×ℝ):(P×Bool)⊕Bool→ℝ:=
  Sum.elim (fun u=>publicManySlice u.1 u.2 (fun z=>publicManyProb p z*(x z).2)/bernProb p u.2)
    (fun sign=>publicManySelectedEven p x+
      (if sign then publicManySelectedOdd p x/p else -publicManySelectedOdd p x/(1-p)))
theorem public_many_constraint_linear (p:ℝ):
    ∃ f:((P→Bool)→ℝ×ℝ)→ₗ[ℝ]((P×Bool)⊕Bool→ℝ),∀ x,f x=publicManyConstraintMap p x:=by
  refine ⟨{toFun:=publicManyConstraintMap p,map_add':=?_,map_smul':=?_},fun _=>rfl⟩
  · intro x y;ext u;cases u with
    | inl u=>
      simp only [publicManyConstraintMap,Sum.elim_inl,Pi.add_apply,Prod.snd_add]
      have E:publicManySlice u.1 u.2 (fun z=>publicManyProb p z*((x z).2+(y z).2))=
        publicManySlice u.1 u.2 (fun z=>publicManyProb p z*(x z).2)+publicManySlice u.1 u.2 (fun z=>publicManyProb p z*(y z).2):=by
        unfold publicManySlice;rw [←sum_add_distrib];apply sum_congr rfl;intro z _;split <;> simp_all <;> ring
      rw [E,add_div]
    | inr b=>cases b <;> simp [publicManyConstraintMap,publicManySelectedEven,publicManySelectedOdd,mul_add,sum_add_distrib] <;> ring
  · intro r x;ext u;cases u with
    | inl u=>
      simp only [publicManyConstraintMap,Sum.elim_inl,Pi.smul_apply,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
      have E:publicManySlice u.1 u.2 (fun z=>publicManyProb p z*(r*(x z).2))=
        r*publicManySlice u.1 u.2 (fun z=>publicManyProb p z*(x z).2):=by
        rw [←public_many_slice_mul];apply congrArg (publicManySlice u.1 u.2);funext z;ring
      rw [E];ring
    | inr b=>cases b <;> simp [publicManyConstraintMap,publicManySelectedEven,publicManySelectedOdd,smul_eq_mul] <;>
        simp_rw [mul_left_comm (a:=publicManyProb p _),←mul_sum] <;> ring
theorem public_many_constraint_iff (p B:ℝ) (hp:0<p) (hp1:p<1) (x:(P→Bool)→ℝ×ℝ):
    publicManyConstraintMap p x∈publicBitBudgetBox B↔publicManyRegionClosed p B true x:=by
  have pp(v:Bool):0<bernProb p v:=by cases v <;> simp [bernProb,hp,sub_pos.mpr hp1]
  constructor
  · intro H
    change ∀ u,publicManyConstraintMap p x u≤B at H
    refine ⟨fun i v=>(div_le_iff₀ (pp v)).mp (H (Sum.inl (i,v))),?_⟩
    rw [add_max];exact max_le (H (Sum.inr true)) (H (Sum.inr false))
  · intro H u
    change (∀ i v,publicManySlice i v (fun z=>publicManyProb p z*(x z).2)≤B*bernProb p v)∧
      publicManySelectedEven p x+max (publicManySelectedOdd p x/p) (-publicManySelectedOdd p x/(1-p))≤B at H
    cases u with
    | inl u=>exact (div_le_iff₀ (pp u.2)).mpr (H.1 u.1 u.2)
    | inr b=>
      cases b
      · exact (add_le_add_left (le_max_right _ _) _).trans H.2
      · exact (add_le_add_left (le_max_left _ _) _).trans H.2
#print axioms public_many_constraint_linear
#print axioms public_many_constraint_iff
end
end DecisionDispatch
