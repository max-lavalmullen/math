import MathProofs.EqualMeansFrontier.EqualMeansTailMargin
namespace OrderValue
noncomputable section

/-- If the stop expectation itself exceeds a threshold at least one, mass
strictly above that threshold must be positive. -/
theorem tailProbability_pos_of_stop {n : ℕ} (X : Law n) {u : ℝ}
    (hu : 1≤u) (h : u<stop X 1) : 0<tailProbability X u := by
  by_contra! h0
  have E : ∀ i, X.p i * (if u < X.x i then (1:ℝ) else 0)=0 := by
    intro i
    have H := Finset.single_le_sum (f:=fun i => X.p i * (if u<X.x i then (1:ℝ) else 0))
      (fun j _ => mul_nonneg (X.pp j) (by split <;> norm_num)) (Finset.mem_univ i)
    unfold tailProbability at h0
    exact le_antisymm (H.trans h0) (mul_nonneg (X.pp i) (by split <;> norm_num))
  have L (i : Fin n) : X.p i*max (X.x i) 1 ≤ X.p i*u := by
    by_cases hxi : u<X.x i
    · have hp := E i
      simp only [hxi,if_true,mul_one] at hp
      rw [hp,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (max_le (le_of_not_gt hxi) hu) (X.pp i)
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => L i)
  simp only [←Finset.sum_mul,X.mass,one_mul] at S
  exact (not_lt_of_ge S) h

#print axioms tailProbability_pos_of_stop
end
end OrderValue
