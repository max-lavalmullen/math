import MathProofs.EqualMeansFrontier.EqualMeansTailEscape
import MathProofs.EqualMeansFrontier.EqualMeansShoulderOvershoot
namespace OrderValue
noncomputable section

/-- A unit-mean shoulder can retain at most m times its capped mean plus
its bounded overshoot below u. The remaining mean must escape above u. -/
theorem shoulder_escape_mean {n : ℕ} (X : Law n) {m u : ℝ} (hm : 1≤m)
    (hx : mu X=1) :
    1-m*(2-stop X 1)-boundedShoulderOvershoot X m u ≤ tailMeanAbove X u := by
  have P (x : ℝ) (x0 : 0≤x) :
      x ≤ m*min x 1+max 0 (min x u-m)+(if u<x then x else 0) := by
    have cap0 : 0≤min x 1 := le_min x0 (by norm_num)
    have m0 : 0≤m := by linarith
    by_cases H : u<x
    · rw [if_pos H]
      linarith only [mul_nonneg m0 cap0,le_max_left 0 (min x u-m)]
    · rw [if_neg H,add_zero,min_eq_left (le_of_not_gt H)]
      by_cases W : x≤1
      · rw [min_eq_left W]
        have M := mul_le_mul_of_nonneg_right hm x0
        linarith only [M,le_max_left 0 (x-m)]
      · rw [min_eq_right (le_of_not_ge W),mul_one]
        linarith only [le_max_right 0 (x-m)]
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (P (X.x i) (X.xp i)) (X.pp i))
  simp only [mul_add,mul_left_comm (X.p _),Finset.sum_add_distrib,←Finset.mul_sum] at S
  have E : ∑ i,X.p i*min (X.x i) 1 = 2-stop X 1 := by
    have P := Finset.sum_congr (show (Finset.univ : Finset (Fin n))=Finset.univ from rfl) (fun i _ =>
      congrArg (fun y : ℝ => X.p i*y) (min_add_max (X.x i) 1))
    simp only [mul_add,Finset.sum_add_distrib,mul_one,X.mass] at P
    change (∑ i,X.p i*min (X.x i) 1)+stop X 1=mu X+1 at P
    rw [hx] at P
    linarith
  rw [E] at S
  change mu X ≤ m*(2-stop X 1)+boundedShoulderOvershoot X m u+tailMeanAbove X u at S
  rw [hx] at S
  linarith

#print axioms shoulder_escape_mean
end
end OrderValue
