import MathProofs.DecisionStoppingErasedMarked
import MathProofs.DecisionStoppingErasedLowWeights
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer
noncomputable section
variable {m l : ℕ}

/-- Low-reveal regime: first m dates always included, last selected from
tail. A separate mark selects a default in the prefix or the maximum. -/
def lowBook (i : Fin (l+1)) (z : Fin (m+1)) : Fin (m+l+1) :=
  if h : z.val < m then ⟨z.val,by omega⟩ else ⟨m+i.val,by omega⟩

def earlyDate (l : ℕ) (k : Fin m) : Fin (m+l+1) := ⟨k.val,by omega⟩
def lateDate (m : ℕ) (i : Fin (l+1)) : Fin (m+l+1) := ⟨m+i.val,by omega⟩
def lowMark (i : Fin (l+1)) (j : Option (Fin m)) : Fin (m+l+1) :=
  match j with | none => lateDate m i | some k => earlyDate l k

theorem lowBook_mem (i : Fin (l+1)) (k : Fin (m+l+1)) :
    k∈pureBook (lowBook i) ↔ k.val < m ∨ k=lateDate m i := by
  classical
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    unfold lowBook;split
    · exact Or.inl ‹_›
    · exact Or.inr rfl
  · intro h
    rcases h with h|rfl
    · refine mem_image.mpr ⟨⟨k.val,by omega⟩,mem_univ _,?_⟩
      unfold lowBook;rw [dif_pos h]
    · refine mem_image.mpr ⟨Fin.last m,mem_univ _,?_⟩
      unfold lowBook
      rw [dif_neg (by simp)];rfl

theorem lowBook_last (i : Fin (l+1)) : bookLast (lowBook (m:=m) i)=lateDate m i := by
  apply le_antisymm
  · obtain h := (lowBook_mem i _).mp (bookLast_in (lowBook (m:=m) i))
    rcases h with h|h
    · change (bookLast (lowBook (m:=m) i)).val ≤ m+i.val;omega
    · rw [h]
  · apply (pureBook (lowBook (m:=m) i)).le_max'
    exact (lowBook_mem i _).mpr (Or.inr rfl)

theorem lowMark_mem (i : Fin (l+1)) (j : Option (Fin m)) : lowMark i j∈pureBook (lowBook i) := by
  rw [lowBook_mem]
  cases j with
  | none => exact Or.inr rfl
  | some k => exact Or.inl k.isLt

def lowMarkIndex (j : Option (Fin m)) : Fin (m+1) :=
  match j with | none=>Fin.last m | some k=>k.castSucc

theorem lowMarkIndex_exact (i : Fin (l+1)) (j : Option (Fin m)) :
    lowBook i (lowMarkIndex j)=lowMark i j := by
  cases j with
  | none=>simp [lowBook,lowMarkIndex,lowMark,lateDate]
  | some k=>simp [lowBook,lowMarkIndex,lowMark,earlyDate,k.isLt]

#print axioms lowBook_mem
#print axioms lowBook_last
#print axioms lowMarkIndex_exact
end
end DecisionStoppingErasedAdvice
