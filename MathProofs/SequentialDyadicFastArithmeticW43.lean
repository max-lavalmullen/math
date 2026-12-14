import MathProofs.SequentialFineOneSideW43

namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 2200000

theorem mul_of_nonnegative_left_w43 (A B : DyadicBox)
    (ha : 0 ≤ A.lo) (hao : A.lo ≤ A.hi) (hbo : B.lo ≤ B.hi) :
    A.mul B =
    ⟨min (A.lo*B.lo) (A.hi*B.lo)/scale,
      ceilQuot (max (A.lo*B.hi) (A.hi*B.hi)) scale⟩ := by
  have hl := mul_le_mul_of_nonneg_left hbo ha
  have hh := mul_le_mul_of_nonneg_left hbo (ha.trans hao)
  unfold mul min4 max4
  rw [min_eq_left hl,min_eq_left hh,max_eq_right hl,max_eq_right hh]

/-- Exact fast path for a nonnegative left box, including a signed right box.
    The fallback preserves even unordered input behavior. -/
def mulFastLeftW43 (A B : DyadicBox) : DyadicBox :=
  if 0 ≤ A.lo ∧ A.lo ≤ A.hi ∧ B.lo ≤ B.hi then
    if 0 ≤ B.lo then
      ⟨A.lo*B.lo/scale,ceilQuot (A.hi*B.hi) scale⟩
    else
      ⟨min (A.lo*B.lo) (A.hi*B.lo)/scale,
        ceilQuot (max (A.lo*B.hi) (A.hi*B.hi)) scale⟩
  else A.mul B

theorem mulFastLeft_eq_w43 (A B : DyadicBox) : mulFastLeftW43 A B = A.mul B := by
  unfold mulFastLeftW43
  split
  next h =>
    split
    next hb => exact (mul_of_nonnegative_w43 A B h.1 h.2.1 hb h.2.2).symm
    next _ => exact (mul_of_nonnegative_left_w43 A B h.1 h.2.1 h.2.2).symm
  next _ => rfl

def exactSquareFastW43 (A : DyadicBox) : DyadicBox :=
  if 0 ≤ A.lo ∧ A.lo ≤ A.hi then
    ((⟨A.lo*A.lo/scale,ceilQuot (A.hi*A.hi) scale⟩ : DyadicBox)).clampNonneg
  else if A.lo ≤ A.hi ∧ A.hi ≤ 0 then
    ((⟨A.hi*A.hi/scale,ceilQuot (A.lo*A.lo) scale⟩ : DyadicBox)).clampNonneg
  else A.squareBox

theorem exactSquareFast_eq_w43 (A : DyadicBox) : exactSquareFastW43 A = A.squareBox := by
  unfold exactSquareFastW43 squareBox
  split
  next h => rw [mul_of_nonnegative_w43 A A h.1 h.2 h.1 h.2]
  next _ =>
    split
    next h =>
      have hll : A.lo ≤ 0 := h.1.trans h.2
      have h₁ := mul_le_mul_of_nonpos_left h.1 hll
      have h₂ := mul_le_mul_of_nonpos_left h.1 h.2
      have h₃ := mul_le_mul_of_nonpos_right h.1 hll
      have h₄ := mul_le_mul_of_nonpos_right h.1 h.2
      unfold mul min4 max4
      rw [min_eq_right h₁,min_eq_right h₂,min_eq_right h₄,
        max_eq_left h₁,max_eq_left h₂,max_eq_left h₃]
    next _ => rfl

def divHalfFastW43 (B : DyadicBox) : DyadicBox :=
  if B.lo ≤ B.hi then B.divInt 2 else (ratio 1 2).mul B

theorem divHalfFast_eq_w43 (B : DyadicBox) :
    divHalfFastW43 B = (ratio 1 2).mul B := by
  unfold divHalfFastW43
  split
  next h =>
    let H : ℤ := 2^127
    have hH : 0 ≤ H := by positivity
    have hscale : scale = H*2 := by decide +kernel
    have he : (ratio 1 2) = point H := by decide +kernel
    rw [he]
    have hm : (point H).mul B = B.mul (point H) := by
      unfold mul point
      have hmul := mul_le_mul_of_nonneg_right h hH
      simp [min4,max4,Int.mul_comm,min_eq_left hmul,max_eq_right hmul]
    rw [hm,mul_nonnegative_point_w41 B H h hH]
    have eq (v : ℤ) : v*H/scale = v/2 := by
      rw [hscale,Int.mul_comm v H,Int.mul_ediv_mul_of_pos]
      dsimp [H]; positivity
    have eq' (v : ℤ) : ceilQuot (v*H) scale = ceilQuot v 2 := by
      unfold ceilQuot
      rw [← neg_mul,eq]
    simp only [divInt,eq,eq']
  next _ => rfl

#print axioms mulFastLeft_eq_w43
#print axioms exactSquareFast_eq_w43
#print axioms divHalfFast_eq_w43
end MathProofs.SequentialRobustLearning
