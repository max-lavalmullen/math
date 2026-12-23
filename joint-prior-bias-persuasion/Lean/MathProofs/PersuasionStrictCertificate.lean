import MathProofs.PersuasionFacetBisectionAccuracy

/-! If the true retained inequalities are all strict at an interior
likelihood, every original comparison is strict. This covers omitted
redundant comparisons even when they tie along the candidate boundary. -/
namespace JointPriorBiasPersuasion
open Set Metric
noncomputable section

theorem strict_retained_rows_imply_all_strict {J : Type*} [Fintype J] {d : ℕ}
    (rows : Finset J) (f : J → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hrepr : keepAffineComparisons (coordinateSimplex d) f rows =
      keepAffineComparisons (coordinateSimplex d) f Finset.univ)
    (seed x : Fin d → ℝ) (hseed : ∀ j, 0 < f j seed)
    (hx : x∈openCoordinateSimplex d) (hpos : ∀ j∈rows, 0 < f j x) :
    ∀ j, 0 < f j x := by
  let U : Set (Fin d → ℝ) := openCoordinateSimplex d ∩
    (⋂ k ∈ rows, {v | 0 < f k v})
  have hU : IsOpen U := by
    apply (openCoordinateSimplex_isOpen d).inter
    apply isOpen_biInter_finset
    intro k _
    exact isOpen_lt continuous_const
      ((AffineMap.continuous_linear_iff).mp (f k).linear.continuous_of_finiteDimensional)
  have hxU : x∈U := ⟨hx,by simpa using hpos⟩
  have Hall (z : Fin d → ℝ) (hz : z∈U) : ∀ j, 0 ≤ f j z := by
    have hpos' : ∀ j∈rows, 0 < f j z := by simpa using hz.2
    have h := show z∈keepAffineComparisons (coordinateSimplex d) f rows from
      ⟨openChart_subset_closed d hz.1,fun k hk ↦ (hpos' k hk).le⟩
    rw [hrepr] at h
    exact fun j ↦ h.2 j (Finset.mem_univ _)
  intro j
  by_contra! hj
  have hzero : f j x=0 := le_antisymm hj (Hall x hxU j)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let t := r/(2*(‖x-seed‖+1))
  have ht : 0 < t := div_pos hr (by positivity)
  let y := x+t • (x-seed)
  have hy : y∈U := by
    apply hball
    rw [mem_ball,dist_eq_norm]
    change ‖x+t • (x-seed)-x‖<r
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity : 0 < 2*(‖x-seed‖+1))).2
      (by nlinarith [mul_nonneg hr.le (norm_nonneg (x-seed))])
  have hyEq : y=(1-(-t)) • x+(-t) • seed := by
    funext i
    change x i+t*(x i-seed i)=(1-(-t))*x i+(-t)*seed i
    ring
  have hnon := Hall y hy j
  rw [hyEq,affine_interpolation,hzero,mul_zero,zero_add] at hnon
  linarith [mul_pos ht (hseed j)]

#print axioms strict_retained_rows_imply_all_strict

end
end JointPriorBiasPersuasion
