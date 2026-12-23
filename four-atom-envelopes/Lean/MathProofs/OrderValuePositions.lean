import MathProofs.OrderValueFamily
import Mathlib.Order.Interval.Finset.Fin

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

abbrev Pos (m : ℕ) := Σ h : Fin (m+2), { c : Fin (m+2) // c≠h }

theorem distinct_positions (m : ℕ) (h : Fin (m+2)) :
    Fintype.card { c : Fin (m+2) // c≠h }=m+1 := by
  classical
  let f : Fin (m+1) → {c : Fin (m+2) // c≠h} :=
    fun k=>⟨h.succAbove k,h.succAbove_ne k⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j E
      exact h.succAbove_right_injective (congrArg Subtype.val E)
    · intro c
      obtain ⟨j,E⟩:=Fin.exists_succAbove_eq c.property
      exact ⟨j,Subtype.ext E⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem ordered_pos_count (m : ℕ) : Fintype.card (Pos m)=(m+1)*(m+2) := by
  classical
  unfold Pos
  rw [Fintype.card_sigma]
  simp [distinct_positions,mul_comm]

def hiAt (m r : ℕ) : Fin (m+2) :=
  ⟨m-r,by have := Nat.sub_le m r; omega⟩

theorem after_high_count (m r : ℕ) (hr : r≤m) :
    (Finset.Ioi (hiAt m r)).card=r+1 := by
  rw [Fin.card_Ioi]
  unfold hiAt
  dsimp
  omega

theorem high_first_weight (m : ℕ) :
    (∑ r∈range (m+1), ((r+1:ℕ):ℝ))/denominator m=1/2 := by
  simp only [Nat.cast_add,Nat.cast_one,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,sum_naturals]
  have H : ((m+1:ℕ):ℝ)≠0 := by positivity
  have J : ((m+2:ℕ):ℝ)≠0 := by positivity
  unfold denominator
  field_simp [H,J]
  push_cast
  ring

#print axioms ordered_pos_count
#print axioms after_high_count
#print axioms high_first_weight
end
end OrderValue
