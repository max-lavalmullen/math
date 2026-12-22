import MathProofs.EqualMeansFrontier.EqualMeansStrictRatio
namespace OrderValue
noncomputable section

def tailMeanAbove {n : ℕ} (X : Law n) (u : ℝ) : ℝ :=
  ∑ i, X.p i * (if u < X.x i then X.x i else 0)

theorem tailMeanAbove_nonneg {n : ℕ} (X : Law n) (u : ℝ) :
    0 ≤ tailMeanAbove X u := by
  unfold tailMeanAbove
  exact Finset.sum_nonneg fun i _ => mul_nonneg (X.pp i) (by split <;> simp [X.xp i])

/-- Excess stop value over a threshold bounds the tail mean from below. -/
theorem stop_le_threshold_add_tailMean {n : ℕ} (X : Law n) {u : ℝ}
    (hu : 1≤u) :
    stop X 1 ≤ u+tailMeanAbove X u := by
  have P (x : ℝ) : max x 1 ≤ u+(if u<x then x else 0) := by
    by_cases h : u<x
    · rw [if_pos h,max_eq_left (hu.trans h.le)]
      linarith
    · rw [if_neg h,add_zero]
      exact max_le (le_of_not_gt h) hu
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (P (X.x i)) (X.pp i))
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,X.mass,one_mul] at S
  exact S

/-- Move a tail mean to any fixed larger or smaller cutoff, losing at most
the cutoff times the original tail probability. -/
theorem tailMean_shift_lower {n : ℕ} (X : Law n) (u R : ℝ) (R0 : 0≤R) :
    tailMeanAbove X u-R*tailProbability X u ≤ tailMeanAbove X R := by
  have P (x : ℝ) (hx : 0≤x) :
      (if u<x then x else 0)-R*(if u<x then 1 else 0) ≤ (if R<x then x else 0) := by
    by_cases U : u<x <;> by_cases V : R<x <;> simp only [U,V,if_true,if_false] <;> linarith
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (P (X.x i) (X.xp i)) (X.pp i))
  simp only [mul_sub,mul_left_comm (X.p _),Finset.sum_sub_distrib,←Finset.mul_sum] at S
  exact S

/-- Quantitative near-optimality forces a nonvanishing tail mean, even at any
fixed large threshold, although the probability of the high tail tends to zero. -/
theorem equal_local_tail_escape {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1)
    {a b c ε R : ℝ} (ha : stop X 1=1+a) (hb : stop Y 1=1+b) (hc : stop Z 1=1+c)
    (a0 : 0≤a) (a1 : a≤1/100) (b0 : 27/100≤b) (b1 : b≤57/200)
    (c0 : 94/125≤c) (c1 : c≤781/1000) (R0 : 0≤R)
    (hε : 3*((4*equalFrontierLambda+1)*hF (stop X) (stop Y) (stop Z)-
        4*equalFrontierLambda*rF (stop X) (stop Y) (stop Z)) ≤ ε) :
    a≤5*ε ∧ |b-c/(2+c)|≤ε ∧ 3*(c-equalFrontierC)^2≤ε ∧
      tailProbability Z (1+b)≤ε/2 ∧
      c-b-R*ε/2≤tailMeanAbove Z R := by
  have P := (equal_frontier_local_finite_margin X Y Z mx my mz ha hb hc a0 a1 b0 b1 c0 c1).trans hε
  have A : 0≤a/5 := by positivity
  have B := abs_nonneg (b-c/(2+c))
  have C : 0≤3*(c-equalFrontierC)^2 := by positivity
  have T := tailProbability_nonneg Z (1+b)
  have k0 : 0≤equalFrontierLambda := by linarith [equalFrontier_lambda_range.1]
  have ba : 0≤b-a := by linarith
  have D := mul_nonneg (mul_nonneg k0 ba) T
  have coeff : 2≤equalFrontierLambda*(b-a) := by
    have H := mul_le_mul equalFrontier_lambda_range.1
      (show (26/100:ℝ)≤b-a by linarith) (by norm_num : (0:ℝ)≤26/100) k0
    linarith only [H]
  have E := mul_le_mul_of_nonneg_right coeff T
  have prob : tailProbability Z (1+b)≤ε/2 := by linarith only [P,A,B,C,E]
  have mean := stop_le_threshold_add_tailMean Z (show 1≤1+b by linarith)
  rw [hc] at mean
  have sh := tailMean_shift_lower Z (1+b) R R0
  have M := mul_le_mul_of_nonneg_left prob R0
  exact ⟨by linarith only [P,B,C,D],by linarith only [P,A,C,D],by linarith only [P,A,B,D],prob,
    by linarith only [mean,sh,M]⟩

#print axioms tailMeanAbove_nonneg
#print axioms stop_le_threshold_add_tailMean
#print axioms tailMean_shift_lower
#print axioms equal_local_tail_escape
end
end OrderValue
