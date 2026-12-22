import MathProofs.OrderValueEqualMeansUpperFamily

namespace OrderValue
noncomputable section
set_option maxHeartbeats 600000

theorem equalFrontier_c_range : (3/4:ℝ)≤equalFrontierC ∧ equalFrontierC≤4/5 := by
  have P := Real.sqrt_nonneg 34
  have S := Real.sq_sqrt (show (0:ℝ)≤34 by norm_num)
  have L : (23/4:ℝ)≤Real.sqrt 34 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0≤23/4-Real.sqrt 34 by linarith)
      (show 0≤23/4+Real.sqrt 34 by linarith)]
  have U : Real.sqrt 34≤6 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0≤Real.sqrt 34-6 by linarith)
      (show 0≤Real.sqrt 34+6 by linarith)]
  unfold equalFrontierC
  constructor <;> linarith

/-- Any strictly stronger retention claim fails already for finite
nonnegative unit-mean offers. This is the constructive upper direction. -/
theorem equal_frontier_upper_sharp {K : ℝ} (hK : 4*equalFrontierLambda<K) :
    ∃ A : Law 1, ∃ B : Law 2, ∃ C : Law 3,
      mu A=1 ∧ mu B=1 ∧ mu C=1 ∧
      (K+1)*hF (stop A) (stop B) (stop C) < K*rF (stop A) (stop B) (stop C) := by
  let c := equalFrontierC
  let b := emB c
  let L := 4*equalFrontierLambda
  let J := (c*(1-b)+b*(1-c))/4
  have c0 : (3/4:ℝ)≤c := equalFrontier_c_range.1
  have c1 : c≤4/5 := equalFrontier_c_range.2
  have b1 : b≤1/3 := (emB_bounds c0 c1).2
  have bp : 0<b := div_pos (by linarith) (by linarith)
  have hp : 0<K := by linarith [equalFrontier_lambda_range.1]
  have kpos : 0<K-L := sub_pos.mpr hK
  have Jp : 0<J := by
    unfold J
    apply div_pos _ (by norm_num)
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
      (mul_nonneg bp.le (by linarith))
  let ε := min (1/100) ((K-L)*J/(K*b))
  have ep : 0<ε := lt_min (by norm_num) (div_pos (mul_pos kpos Jp) (mul_pos hp bp))
  have eu : ε≤1/100 := min_le_left _ _
  have near : ε*(K*b)≤(K-L)*J :=
    (le_div_iff₀ (mul_pos hp bp)).mp (min_le_right _ _)
  have CJ : 3+2*c+(1+c)*b/2=L*J := by
    have P := equal_frontier_boundary_square c
    have Z : 5*c^2+15*c+12-2*equalFrontierLambda*c*(3-c)=0 := by
      simpa [c] using P
    unfold J L b emB
    field_simp [show 2+c≠0 by linarith]
    linear_combination (4*(2+c))*Z
  obtain ⟨A,B,C,ma,mb,mc,h,j⟩ := equal_means_upper_family c0 c1 ep eu
  change 3 * hF (stop A) (stop B) (stop C)=3+2*c+(1+c)*b/2 at h
  change 3*(rF (stop A) (stop B) (stop C)-hF (stop A) (stop B) (stop C))=
      (c*(1-b)+b*(1-c-ε))/4 at j
  rw [CJ] at h
  have j' : 3*(rF (stop A) (stop B) (stop C)-hF (stop A) (stop B) (stop C))=
      J-b*ε/4 := by rw [j]; unfold J; ring
  refine ⟨A,B,C,ma,mb,mc,?_⟩
  have w : 0<(K-L)*J := mul_pos kpos Jp
  have w' := congrArg (fun t : ℝ => K*t) j'
  dsimp only at w'
  nlinarith only [near,w,h,w']

#print axioms equal_frontier_upper_sharp
end
end OrderValue
