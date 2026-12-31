import MathProofs.DecisionStoppingAdviceUniformSubset
import MathProofs.DecisionStoppingAdviceBookEqualizer
namespace DecisionStoppingAdvice
open Finset
noncomputable section
variable {q d m : ℕ}

def earlyEmbed (q d : ℕ) : Fin q ↪ Fin (q+d+1) :=
  ⟨Fin.castLE (by omega),fun x y h=>Fin.ext (congrArg (fun v : Fin (q+d+1)=>v.val) h)⟩

def topDate (q : ℕ) (i : Fin (d+1)) : Fin (q+d+1) := ⟨q+i.val,by omega⟩
def special (i : Fin (d+1)) (b : Bool) : Prop := i.val ≠ 0 ∧ b=true
instance (i : Fin (d+1)) (b : Bool) : Decidable (special i b) := by unfold special;infer_instance

def earlierBook (q d m : ℕ) (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) : Finset (Fin (q+d+1)) :=
  (permSubset (prefixSet q (if special i b then m-1 else m)) p).map (earlyEmbed q d)

def plateauBook (q d m : ℕ) (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) : Finset (Fin (q+d+1)) :=
  insert (topDate q i) (if special i b then insert (topDate q (0 : Fin (d+1))) (earlierBook q d m i b p) else earlierBook q d m i b p)

theorem earlierBook_val (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) (k : Fin (q+d+1))
    (H : k∈earlierBook q d m i b p) : k.val < q := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp H
  exact j.isLt

theorem earlierBook_card (H : m ≤ q) (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) :
    (earlierBook q d m i b p).card=(if special i b then m-1 else m) := by
  unfold earlierBook
  rw [card_map,permSubset_card,prefixSet_card]
  split <;> omega

theorem plateauBook_card (H : m ≤ q) (M : 0 < m) (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) :
    (plateauBook q d m i b p).card=m+1 := by
  have T : topDate q i∉earlierBook q d m i b p := fun h=>by
    have := earlierBook_val i b p _ h; change q+i.val < q at this;omega
  have Z : topDate q (0:Fin (d+1))∉earlierBook q d m i b p := fun h=>by
    have := earlierBook_val i b p _ h; change q+0 < q at this;omega
  unfold plateauBook
  by_cases S : special i b
  · have E : topDate q i≠topDate q (0:Fin (d+1)) := by
      intro e;have V:=congrArg Fin.val e;change q+i.val=q+0 at V;exact S.1 (by omega)
    rw [if_pos S,card_insert_of_not_mem (by simp [E,T]),card_insert_of_not_mem Z,earlierBook_card H i b p,if_pos S]
    omega
  · rw [if_neg S,card_insert_of_not_mem T,earlierBook_card H i b p,if_neg S]

theorem plateauBook_max (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) :
    ∀ k∈plateauBook q d m i b p,k≤topDate q i := by
  intro k h
  unfold plateauBook at h
  rcases mem_insert.mp h with rfl|h
  · rfl
  · by_cases S : special i b
    · rw [if_pos S] at h
      rcases mem_insert.mp h with rfl|h
      · change q+0 ≤ q+i.val;omega
      · have V:=earlierBook_val i b p k h;change k.val≤q+i.val;omega
    · rw [if_neg S] at h
      have V:=earlierBook_val i b p k h;change k.val≤q+i.val;omega

def plateauDecoder (H : m ≤ q) (M : 0 < m) (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) : Fin (m+1) → Fin (q+d+1) :=
  (plateauBook q d m i b p).orderEmbOfFin (plateauBook_card H M i b p)

theorem plateauDecoder_book (H : m ≤ q) (M : 0 < m) (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) :
    pureBook (plateauDecoder H M i b p)=plateauBook q d m i b p := by
  apply eq_of_subset_of_card_le
  · intro k h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact orderEmbOfFin_mem _ _ _
  · rw [plateauBook_card H M i b p]
    unfold pureBook plateauDecoder
    rw [card_image_of_injective _ ((plateauBook q d m i b p).orderEmbOfFin (plateauBook_card H M i b p)).injective]
    simp

theorem plateauDecoder_last (H : m ≤ q) (M : 0 < m) (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) :
    bookLast (plateauDecoder H M i b p)=topDate q i := by
  apply le_antisymm
  · apply plateauBook_max (m:=m) i b p
    rw [←plateauDecoder_book H M i b p]; exact bookLast_in _
  · apply (pureBook (plateauDecoder H M i b p)).le_max'
    rw [plateauDecoder_book H M i b p]
    simp [plateauBook]

theorem early_mem (H : m ≤ q) (M : 0 < m) (i : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) (k : Fin q) :
    earlyEmbed q d k∈pureBook (plateauDecoder H M i b p) ↔
      k∈permSubset (prefixSet q (if special i b then m-1 else m)) p := by
  rw [plateauDecoder_book H M i b p]
  have A : earlyEmbed q d k≠topDate q i := by
    intro e;have V:=congrArg Fin.val e;change k.val=q+i.val at V;omega
  have B : earlyEmbed q d k≠topDate q (0:Fin (d+1)) := by
    intro e;have V:=congrArg Fin.val e;change k.val=q+0 at V;omega
  unfold plateauBook earlierBook
  by_cases S : special i b <;> simp [S,A,B]

theorem top_mem (H : m ≤ q) (M : 0 < m) (i l : Fin (d+1)) (b : Bool) (p : Equiv.Perm (Fin q)) :
    topDate q l∈pureBook (plateauDecoder H M i b p) ↔ l=i ∨ (l=0 ∧ special i b) := by
  rw [plateauDecoder_book H M i b p]
  have T : topDate q l∉earlierBook q d m i b p := fun h=>by
    have := earlierBook_val i b p _ h;change q+l.val < q at this;omega
  have E (x y : Fin (d+1)) : topDate q x=topDate q y ↔ x=y := by
    constructor
    · intro e;apply Fin.ext;have V:=congrArg Fin.val e;change q+x.val=q+y.val at V;omega
    · rintro rfl;rfl
  unfold plateauBook
  by_cases S : special i b <;> simp [S,T,E]

#print axioms plateauDecoder_book
#print axioms plateauDecoder_last
#print axioms early_mem
#print axioms top_mem
end
end DecisionStoppingAdvice
