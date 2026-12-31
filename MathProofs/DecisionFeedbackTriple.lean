import MathProofs.DecisionFeedbackCore
namespace DecisionFeedback
open Finset
noncomputable section
variable {X M : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M]

def uniqueAt (f:X→M) (x:X) : Prop := ∀ y,f y=f x→y=x

def tripleSeparated (f g:X→M) : Prop :=
  ∀ a b c, a≠b→a≠c→b≠c→
    (f a≠f b ∧ f a≠f c ∧ f b≠f c) ∨
      (g a≠g b ∧ g a≠g c ∧ g b≠g c)

theorem triple_unique (f g:X→M) (N:3≤Fintype.card X)
    (T:tripleSeparated f g) (x:X) : uniqueAt f x ∨ uniqueAt g x := by
  classical
  by_contra H
  have Hf : ¬ uniqueAt f x := fun h=>H (Or.inl h)
  have Hg : ¬ uniqueAt g x := fun h=>H (Or.inr h)
  unfold uniqueAt at Hf Hg
  push_neg at Hf Hg
  obtain ⟨y,F,Y⟩:=Hf
  obtain ⟨z,G,Z⟩:=Hg
  by_cases E:y=z
  · subst z
    have NE : ((univ : Finset X)\{x,y}).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff (subset_univ _),card_univ,card_pair Y.symm]
      omega
    obtain ⟨c,hc⟩:=NE
    have hc' : c≠x ∧ c≠y := by simpa using (mem_sdiff.mp hc).2
    rcases T x y c Y.symm hc'.1.symm hc'.2.symm with h|h
    · exact h.1 F.symm
    · exact h.1 G.symm
  · rcases T x y z Y.symm Z.symm E with h|h
    · exact h.1 F.symm
    · exact h.2.1 G.symm

theorem unique_shared_collision {f g:X→M} (U:∀ x,uniqueAt f x ∨ uniqueAt g x)
    {x y z:X} (Y:y≠x) (Z:z≠x) (F:f y=f x) (G:g z=g x) : False := by
  rcases U x with h|h
  · exact Y (h y F)
  · exact Z (h z G)

theorem unique_triple (f g:X→M) (U:∀ x,uniqueAt f x ∨ uniqueAt g x) :
    tripleSeparated f g := by
  intro a b c A B C
  by_contra H
  have HF : f a=f b ∨ f a=f c ∨ f b=f c := by
    by_contra C;push_neg at C;exact H (Or.inl C)
  have HG : g a=g b ∨ g a=g c ∨ g b=g c := by
    by_contra C;push_neg at C;exact H (Or.inr C)
  rcases HF with F|F|F <;> rcases HG with G|G|G
  · exact unique_shared_collision U A.symm A.symm F.symm G.symm
  · exact unique_shared_collision U A.symm B.symm F.symm G.symm
  · exact unique_shared_collision U A C.symm F G.symm
  · exact unique_shared_collision U B.symm A.symm F.symm G.symm
  · exact unique_shared_collision U B.symm B.symm F.symm G.symm
  · exact unique_shared_collision U B C F G
  · exact unique_shared_collision U C.symm A F.symm G
  · exact unique_shared_collision U C B F G
  · exact unique_shared_collision U C.symm C.symm F.symm G.symm

theorem duplicate_avoided (f:X→M) {a b:X} (AB:a≠b) (F:f a=f b)
    {x:X} (U:uniqueAt f x) : f x≠f a := by
  intro h
  exact AB ((U a h.symm).trans (U b (F.symm.trans h.symm)).symm)

theorem triple_capacity_upper (f g:X→M) (N:3≤Fintype.card X)
    (M2:2≤Fintype.card M) (T:tripleSeparated f g) :
    Fintype.card X≤2*(Fintype.card M-1) := by
  classical
  have U:=triple_unique f g N T
  by_cases HF:Function.Injective f
  · have L:=Fintype.card_le_of_injective f HF
    omega
  by_cases HG:Function.Injective g
  · have L:=Fintype.card_le_of_injective g HG
    omega
  obtain ⟨a,b,F,AB⟩:=Function.not_injective_iff.mp HF
  obtain ⟨c,d,G,CD⟩:=Function.not_injective_iff.mp HG
  let S:Finset X:=univ.filter (uniqueAt f)
  let T':Finset X:=univ.filter (fun x=>¬uniqueAt f x)
  have L1 : S.card≤((univ:Finset M).erase (f a)).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have hu:uniqueAt f x:=(mem_filter.mp (show x∈S from hx)).2
      exact mem_erase.mpr ⟨duplicate_avoided f AB F hu,mem_univ _⟩
    · intro x hx y hy e
      exact ((mem_filter.mp (show x∈S from hx)).2 y e.symm).symm
  have L2 : T'.card≤((univ:Finset M).erase (g c)).card := by
    apply card_le_card_of_injOn g
    · intro x hx
      have hu:uniqueAt g x:=(U x).resolve_left (mem_filter.mp (show x∈T' from hx)).2
      exact mem_erase.mpr ⟨duplicate_avoided g CD G hu,mem_univ _⟩
    · intro x hx y hy e
      have hu:uniqueAt g x:=(U x).resolve_left (mem_filter.mp (show x∈T' from hx)).2
      exact (hu y e.symm).symm
  rw [card_erase_of_mem (mem_univ _),card_univ] at L1 L2
  have C : S.card+T'.card=Fintype.card X := by
    simpa [S,T'] using (filter_card_add_filter_neg_card_eq_card (s:=(univ:Finset X)) (uniqueAt f))
  omega

abbrev Leaves (M:Type) [Fintype M] [DecidableEq M] (base:M) :=
  {y:M // y∈(univ:Finset M).erase base}
abbrev Stars (M:Type) [Fintype M] [DecidableEq M] (base:M) :=
  Leaves M base ⊕ Leaves M base

def starFirst (base:M) : Stars M base→M
  | Sum.inl _=>base
  | Sum.inr y=>y.val

def starSecond (base:M) : Stars M base→M
  | Sum.inl y=>y.val
  | Sum.inr _=>base

theorem star_unique (base:M) (x:Stars M base) :
    uniqueAt (starFirst base) x ∨ uniqueAt (starSecond base) x := by
  cases x with
  | inl a =>
    right
    intro y H
    cases y with
    | inl b =>
      apply congrArg Sum.inl
      exact Subtype.ext H
    | inr b =>
      exact False.elim ((mem_erase.mp a.prop).1 H.symm)
  | inr a =>
    left
    intro y H
    cases y with
    | inl b =>
      exact False.elim ((mem_erase.mp a.prop).1 H.symm)
    | inr b =>
      apply congrArg Sum.inr
      exact Subtype.ext H

theorem stars_card (base:M) : Fintype.card (Stars M base) = 2*(Fintype.card M-1) := by
  rw [Fintype.card_sum,Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
  omega

theorem triple_capacity_attained (base:M) (N:Fintype.card X≤2*(Fintype.card M-1)) :
    ∃ f g:X→M,tripleSeparated f g := by
  have H : Fintype.card X≤Fintype.card (Stars M base) := by rwa [stars_card]
  let E : X→Stars M base:=fun x=>(Fintype.equivFin (Stars M base)).symm (Fin.castLE H (Fintype.equivFin X x))
  have inj : Function.Injective E := by
    intro a b h
    apply (Fintype.equivFin X).injective
    apply Fin.ext
    have q:Fin.castLE H (Fintype.equivFin X a)=Fin.castLE H (Fintype.equivFin X b):=(Fintype.equivFin (Stars M base)).symm.injective h
    exact congrArg (fun z:Fin (Fintype.card (Stars M base))=>z.val) q
  refine ⟨fun x=>starFirst base (E x),fun x=>starSecond base (E x),?_⟩
  apply unique_triple
  intro x
  rcases star_unique base (E x) with F|G
  · exact Or.inl (fun y h=>inj (F (E y) h))
  · exact Or.inr (fun y h=>inj (G (E y) h))

theorem triple_context_iff (f g:X→M) :
    tripleSeparated f g ↔ ∀ H:Finset X,H.card=3 →
      Set.InjOn f ↑H ∨ Set.InjOn g ↑H := by
  classical
  constructor
  · intro T H h
    obtain ⟨a,b,c,A,B,C,rfl⟩:=card_eq_three.mp h
    rcases T a b c A B C with F|G
    · left
      intro x hx y hy he
      simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> first | rfl | contradiction | exact False.elim ((by tauto : f x ≠ f y) he)
    · right
      intro x hx y hy he
      simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> first | rfl | contradiction | exact False.elim ((by tauto : g x ≠ g y) he)
  · intro T a b c A B C
    have h : ({a,b,c}:Finset X).card=3 := card_eq_three.mpr ⟨a,b,c,A,B,C,rfl⟩
    rcases T {a,b,c} h with F|G
    · left
      exact ⟨fun e=>A (F (by simp) (by simp) e),fun e=>B (F (by simp) (by simp) e),fun e=>C (F (by simp) (by simp) e)⟩
    · right
      exact ⟨fun e=>A (G (by simp) (by simp) e),fun e=>B (G (by simp) (by simp) e),fun e=>C (G (by simp) (by simp) e)⟩

#print axioms triple_unique
#print axioms triple_capacity_upper
#print axioms triple_capacity_attained
#print axioms triple_context_iff
end
end DecisionFeedback
