import Mathlib
namespace DecisionFeedback
open Finset
noncomputable section

theorem choose_add_lower (a d h : ℕ) :
    a.choose (h+1)+d*a.choose h ≤ (a+d).choose (h+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a+(d+1)=(a+d).succ by omega,Nat.choose_succ_succ]
    have z:=Nat.choose_le_choose h (show a≤a+d by omega)
    rw [Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem choose_add_upper (a d h : ℕ) :
    (a+d).choose (h+1) ≤ a.choose (h+1)+d*(a+d).choose h := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a+(d+1)=(a+d).succ by omega,Nat.choose_succ_succ]
    have z:=Nat.choose_le_choose h (show a+d≤(a+d).succ by omega)
    have w:=Nat.mul_le_mul_left d z
    rw [Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem choose_support (n q h : ℕ) :
    (q.choose (h+1):ℤ)+((n:ℤ)-q)*(q.choose h:ℤ) ≤ (n.choose (h+1):ℤ) := by
  rcases le_total q n with H|H
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le H
    have Z : (q.choose (h+1):ℤ)+(d:ℤ)*(q.choose h:ℤ) ≤ ((q+d).choose (h+1):ℤ) := by exact_mod_cast choose_add_lower q d h
    rw [show ((q+d:ℕ):ℤ)-(q:ℤ)=d by push_cast;ring]
    exact Z
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le H
    have Z : ((n+d).choose (h+1):ℤ) ≤ (n.choose (h+1):ℤ)+(d:ℤ)*((n+d).choose h:ℤ) := by
      exact_mod_cast choose_add_upper n d h
    push_cast at *
    ring_nf at ⊢ Z
    linarith

theorem choose_support_eq (n q h : ℕ) (H : n=q ∨ n=q+1) :
    (q.choose (h+1):ℤ)+((n:ℤ)-q)*(q.choose h:ℤ) = (n.choose (h+1):ℤ) := by
  rcases H with rfl|rfl
  · simp
  · rw [Nat.choose_succ_succ]
    push_cast
    ring

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

def fiberSize (f : X→Y) (y : Y) : ℕ := (univ.filter (fun x=>f x=y)).card

theorem fiber_sum (f : X→Y) : (∑ y,fiberSize f y)=Fintype.card X := by
  unfold fiberSize
  rw [←card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _=>mem_univ _),card_univ]

theorem min_choose_sum (f : X→Y) (h : ℕ) :
    let N:=Fintype.card X
    let L:=Fintype.card Y
    let q:=N/L
    let r:=N%L
    L*q.choose (h+1)+r*q.choose h ≤ ∑ y,(fiberSize f y).choose (h+1) := by
  dsimp
  let N:=Fintype.card X;let L:=Fintype.card Y;let q:=N/L;let r:=N%L
  have H:=sum_le_sum (s:=univ) (fun y _=>choose_support (fiberSize f y) q h)
  have S : (∑ y:Y,(fiberSize f y:ℤ))=(N:ℤ) := by exact_mod_cast fiber_sum f
  have D : (L:ℤ)*q+r=N := by
    exact_mod_cast Nat.div_add_mod N L
  have E : (∑ y:Y,((q.choose (h+1):ℤ)+((fiberSize f y:ℤ)-q)*(q.choose h:ℤ)))=
      (L:ℤ)*(q.choose (h+1):ℤ)+(r:ℤ)*(q.choose h:ℤ) := by
    rw [sum_add_distrib,←sum_mul,sum_sub_distrib,S]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change _=_
    rw [show (N:ℤ)-(L:ℤ)*q=r by linarith]
  rw [E] at H
  exact_mod_cast H

def splitLabel {q r : ℕ} (extra : Fin r → Y) : (Y × Fin q) ⊕ Fin r → Y
  | Sum.inl z=>z.1
  | Sum.inr z=>extra z

def splitFiberEquiv {q r : ℕ} (extra : Fin r → Y) (y:Y) :
    {x : (Y × Fin q) ⊕ Fin r // splitLabel extra x = y} ≃
      Fin q ⊕ {i : Fin r // extra i=y} where
  toFun
    | ⟨Sum.inl z,_⟩=>Sum.inl z.2
    | ⟨Sum.inr z,H⟩=>Sum.inr ⟨z,H⟩
  invFun
    | Sum.inl z=>⟨Sum.inl (y,z),rfl⟩
    | Sum.inr z=>⟨Sum.inr z.val,z.prop⟩
  left_inv x := by
    rcases x with ⟨x,H⟩
    cases x with
    | inl p =>
      rcases p with ⟨a,b⟩
      change a=y at H
      subst a
      rfl
    | inr i=>rfl
  right_inv x := by cases x <;> rfl

theorem extra_card_le_one {r : ℕ} (extra : Fin r → Y) (inj : Function.Injective extra) (y:Y) :
    Fintype.card {i : Fin r // extra i=y} ≤ 1 := by
  haveI : Subsingleton {i : Fin r // extra i=y}:=⟨fun a b=>Subtype.ext (inj (a.prop.trans b.prop.symm))⟩
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

theorem balanced_labels :
    ∃ f : X→Y,∀ y,fiberSize f y=Fintype.card X/Fintype.card Y ∨
      fiberSize f y=Fintype.card X/Fintype.card Y+1 := by
  classical
  let N:=Fintype.card X;let L:=Fintype.card Y;let q:=N/L;let r:=N%L
  have Lpos : 0<L:=Fintype.card_pos
  have RL : r≤L:=(Nat.mod_lt N Lpos).le
  let extra : Fin r→Y:=fun i=>(Fintype.equivFin Y).symm (Fin.castLE RL i)
  have inj : Function.Injective extra := by
    intro a b H;apply Fin.ext
    have h:Fin.castLE RL a=Fin.castLE RL b:=(Fintype.equivFin Y).symm.injective H
    exact congrArg (fun z : Fin L=>z.val) h
  have CP : Fintype.card X=Fintype.card ((Y×Fin q)⊕Fin r) := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.div_add_mod N L).symm
  let E:=Fintype.equivOfCardEq CP
  let f : X→Y:=fun x=>splitLabel extra (E x)
  refine ⟨f,fun y=>?_⟩
  let EE : {x:X // f x=y} ≃ {x : (Y×Fin q)⊕Fin r // splitLabel extra x=y} :=
    { toFun:=fun x=>⟨E x.val,x.prop⟩
      invFun:=fun z=>⟨E.symm z.val,by change splitLabel extra (E (E.symm z.val))=y;rw [E.apply_symm_apply];exact z.prop⟩
      left_inv:=fun x=>Subtype.ext (E.symm_apply_apply _)
      right_inv:=fun z=>Subtype.ext (E.apply_symm_apply _) }
  have card : fiberSize f y=q+Fintype.card {i : Fin r // extra i=y} := by
    unfold fiberSize
    rw [←Fintype.card_subtype, Fintype.card_congr (EE.trans (splitFiberEquiv extra y)),Fintype.card_sum,Fintype.card_fin]
  have h:=extra_card_le_one extra inj y
  change fiberSize f y=q ∨ fiberSize f y=q+1
  omega

theorem choose_sum_balanced (f : X→Y) (h : ℕ)
    (BAL : ∀ y,fiberSize f y=Fintype.card X/Fintype.card Y ∨
      fiberSize f y=Fintype.card X/Fintype.card Y+1) :
    let N:=Fintype.card X
    let L:=Fintype.card Y
    let q:=N/L
    let r:=N%L
    (∑ y,(fiberSize f y).choose (h+1))=L*q.choose (h+1)+r*q.choose h := by
  dsimp
  let N:=Fintype.card X;let L:=Fintype.card Y;let q:=N/L;let r:=N%L
  have H : (∑ y:Y,(fiberSize f y).choose (h+1):ℤ)=
    ∑ y:Y,((q.choose (h+1):ℤ)+((fiberSize f y:ℤ)-q)*(q.choose h:ℤ)) := by
    exact sum_congr rfl fun y _=>(choose_support_eq _ _ _ (BAL y)).symm
  have S : (∑ y:Y,(fiberSize f y:ℤ))=(N:ℤ) := by exact_mod_cast fiber_sum f
  have D : (L:ℤ)*q+r=N := by exact_mod_cast Nat.div_add_mod N L
  rw [sum_add_distrib,←sum_mul,sum_sub_distrib,S] at H
  simp only [sum_const,card_univ,nsmul_eq_mul] at H
  rw [show (N:ℤ)-(L:ℤ)*q=r by linarith] at H
  exact_mod_cast H

#print axioms choose_support
#print axioms min_choose_sum
#print axioms balanced_labels
#print axioms choose_sum_balanced
end
end DecisionFeedback
