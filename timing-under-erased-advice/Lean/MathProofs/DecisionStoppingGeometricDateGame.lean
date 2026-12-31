import MathProofs.DecisionStoppingBoundedFeeMatrix
import MathProofs.DecisionStoppingCostMatrixGame
namespace DecisionStoppingPathwiseTransfer
noncomputable section
open Finset

def feeGame (L C : ℝ) {n : ℕ} (j k : Fin (n+1)) : ℝ :=
  if j < k then L else if k < j then C else 0

def geoSum (r : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), r^j

def geoDate (r : ℝ) {n : ℕ} (j : Fin (n+1)) : ℝ := r^j.val / geoSum r n

theorem geoSum_pos (r : ℝ) (R : 0 ≤ r) (n : ℕ) : 0 < geoSum r n := by
  unfold geoSum
  have H : (1:ℝ) ≤ ∑ j ∈ range (n+1), r^j := by
    simpa using single_le_sum (f:=fun j=>r^j) (fun j _ => pow_nonneg R j)
      (show 0 ∈ range (n+1) by simp)
  linarith

theorem geoDate_sum (r : ℝ) (R : 0 ≤ r) (n : ℕ) :
    (∀ j : Fin (n+1), 0 ≤ geoDate r j) ∧ ∑ j : Fin (n+1), geoDate r j = 1 := by
  constructor
  · intro j; exact div_nonneg (pow_nonneg R _) (geoSum_pos r R n).le
  · unfold geoDate
    rw [← sum_div, Fin.sum_univ_eq_sum_range (fun j => r^j)]
    change geoSum r n / geoSum r n = 1
    exact div_self (geoSum_pos r R n).ne'

theorem geoDate_column (L C r : ℝ) (R : 0 ≤ r) (E : L = C*r)
    (n : ℕ) (k : Fin (n+1)) :
    ∑ j, geoDate r j * feeGame L C j k = C * (1 - 1 / geoSum r n) := by
  have H : (∑ j ∈ range (n+1), if j < k.val then r^j else 0) =
      ∑ j ∈ range k.val, r^j := by
    have S : range k.val ⊆ range (n+1) := range_subset.mpr k.isLt.le
    symm
    calc
      _ = ∑ j ∈ range k.val, if j < k.val then r^j else 0 := by
        apply sum_congr rfl
        intro j hj
        simp [mem_range.mp hj]
      _ = _ := sum_subset S fun j hj h => by simp [show ¬j < k.val from fun t => h (mem_range.mpr t)]
  have X : (∑ j : Fin (n+1), r^j.val * feeGame L C j k) =
      L * (∑ j ∈ range k.val, r^j) +
        C * (∑ j ∈ range (n+1), if k.val < j then r^j else 0) := by
    have E' (j : Fin (n+1)) : r^j.val * feeGame L C j k =
      L * (if j.val < k.val then r^j.val else 0) +
        C * (if k.val < j.val then r^j.val else 0) := by
      unfold feeGame
      rcases lt_trichotomy j k with h|h|h
      · have h' : j.val < k.val := h
        simp [h,h',not_lt.mpr h'.le,mul_comm]
      · subst k; simp
      · have h' : k.val < j.val := h
        simp [h,h',not_lt.mpr h.le,not_lt.mpr h'.le,mul_comm]
    simp_rw [E',sum_add_distrib,←mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < k.val then r^j else 0),
      Fin.sum_univ_eq_sum_range (fun j => if k.val < j then r^j else 0), H]
  have Z := geometric_prefix_balance L C r E n k.val (by omega)
  unfold geoDate
  have Y : (∑ j : Fin (n+1), r^j.val / geoSum r n * feeGame L C j k) =
      (∑ j : Fin (n+1), r^j.val * feeGame L C j k) / geoSum r n := by
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    ring
  rw [Y,X,Z]
  change (C*geoSum r n-C)/geoSum r n = _
  field_simp [ne_of_gt (geoSum_pos r R n)] <;> ring

/-- The reversed geometric distribution equalizes every row with the
same constant, hence gives an exact saddle. -/
theorem geoDate_row (L C r : ℝ) (R : 0 ≤ r) (E : L = C*r)
    (n : ℕ) (j : Fin (n+1)) :
    ∑ k, geoDate r k.rev * feeGame L C j k = C * (1 - 1 / geoSum r n) := by
  have H : (∑ k : Fin (n+1), geoDate r k.rev * feeGame L C j k) =
      ∑ k : Fin (n+1), geoDate r k * feeGame L C k j.rev := by
    calc
      _ = ∑ k : Fin (n+1), geoDate r k.rev * feeGame L C k.rev j.rev := by
        apply sum_congr rfl
        intro k _
        congr 1
        unfold feeGame
        simp only [Fin.rev_lt_rev]
      _ = _ := Equiv.sum_comp Fin.revPerm (fun k => geoDate r k * feeGame L C k j.rev)
  rw [H, geoDate_column L C r R E n]

theorem geometric_date_saddle (L C : ℝ) (LP : 0 ≤ L) (CP : 0 < C) (n : ℕ) :
    let r := L/C
    let α : Fin (n+1) → ℝ := geoDate r
    let q := fun j : Fin (n+1) => α j.rev
    let g := C * (1 - 1 / geoSum r n)
    (∀ j, 0 ≤ α j) ∧ (∑ j, α j)=1 ∧
      (∀ k, 0 ≤ q k) ∧ (∑ k, q k)=1 ∧
      (∀ k, ∑ j, α j*feeGame L C j k = g) ∧
      (∀ j, ∑ k, q k*feeGame L C j k = g) := by
  dsimp
  have R : 0 ≤ L/C := div_nonneg LP CP.le
  have E : L = C*(L/C) := by field_simp
  obtain ⟨N,T⟩ := geoDate_sum (L/C) R n
  refine ⟨N,T,fun k => N k.rev,?_,geoDate_column L C (L/C) R E n,geoDate_row L C (L/C) R E n⟩
  calc
    _ = ∑ k : Fin (n+1), geoDate (L/C) k := Equiv.sum_comp Fin.revPerm (fun k : Fin (n+1) => geoDate (L/C) k)
    _ = 1 := T

#print axioms geoDate_sum
#print axioms geoDate_column
#print axioms geoDate_row
#print axioms geometric_date_saddle
end
end DecisionStoppingPathwiseTransfer
