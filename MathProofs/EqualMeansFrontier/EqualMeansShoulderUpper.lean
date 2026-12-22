import MathProofs.EqualMeansFrontier.EqualMeansShoulderCold
import MathProofs.EqualMeansFrontier.EqualMeansTailEscape
namespace OrderValue
noncomputable section

theorem tailMeanAbove_antitone {n : ℕ} (X : Law n) {u R : ℝ} (h : u≤R) :
    tailMeanAbove X R≤tailMeanAbove X u := by
  unfold tailMeanAbove
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (X.pp i)
  by_cases H : R<X.x i
  · rw [if_pos H,if_pos (h.trans_lt H)]
  · rw [if_neg H]
    exact (by split <;> simp [X.xp i])

theorem unit_tail_one_cold {n : ℕ} (X : Law n) (hx : mu X=1) :
    tailProbability X 1+coldMean X=2-stop X 1 := by
  have P (x : ℝ) : (if 1<x then (1:ℝ) else 0)+(if x≤1 then x else 0)=x+1-max x 1 := by
    by_cases h : 1<x
    · simp [h,not_le_of_gt h,max_eq_left h.le]
    · have h' := le_of_not_gt h
      simp [h,h']
  have H := Finset.sum_congr (show (Finset.univ : Finset (Fin n))=Finset.univ from rfl) (fun i _ =>
    congrArg (fun y : ℝ => X.p i*y) (P (X.x i)))
  simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,X.mass] at H
  change tailProbability X 1+coldMean X=mu X+1-stop X 1 at H
  rw [hx] at H
  linarith only [H]

/-- Conversely the shortfall and cold-mean controls bound the amount of
escaped mean above the upper shoulder cutoff. -/
theorem shoulder_escape_mean_upper {n : ℕ} (X : Law n) {m u : ℝ} (hm : 1≤m)
    (hu : 1≤u) (hx : mu X=1) :
    tailMeanAbove X u ≤ 1-m*(2-stop X 1)+m*(coldMean X+tailProbability X u)+shoulderShortfall X m := by
  have P (x : ℝ) (x0 : 0≤x) :
      m*((if 1<x then (1:ℝ) else 0)-(if u<x then 1 else 0))-
        (if 1<x then max 0 (m-x) else 0) ≤ x-(if u<x then x else 0) := by
    by_cases U : u<x
    · have H : 1<x := hu.trans_lt U
      simp only [U,H,if_true,sub_self,mul_zero,zero_sub]
      exact neg_nonpos.mpr (le_max_left _ _)
    · rw [if_neg U,if_neg U,sub_zero]
      by_cases W : 1<x
      · simp only [W,if_true,sub_zero,mul_one]
        linarith only [le_max_right 0 (m-x)]
      · simp only [W,if_false,sub_self,mul_zero]
        simpa using x0
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (P (X.x i) (X.xp i)) (X.pp i))
  simp only [mul_sub,mul_left_comm (X.p _),Finset.sum_sub_distrib,←Finset.mul_sum] at S
  change m*tailProbability X 1-m*tailProbability X u-shoulderShortfall X m ≤ mu X-tailMeanAbove X u at S
  have E := congrArg (fun z : ℝ => m*z) (unit_tail_one_cold X hx)
  dsimp only at E
  rw [mul_add] at E
  rw [hx] at S
  linarith only [S,E]

#print axioms tailMeanAbove_antitone
#print axioms unit_tail_one_cold
#print axioms shoulder_escape_mean_upper
end
end OrderValue
