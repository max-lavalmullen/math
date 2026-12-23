import MathProofs.PersuasionFacetFitRate

/-! Identify the exact fitted graph with the actual supporting affine
comparison and propagate a uniform coefficient error on the simplex. -/
namespace JointPriorBiasPersuasion
open Set Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def facetResidual (v : I → ℝ) (pivot : I) (x : I → ℝ) : ℝ :=
  x pivot-maskedFitAffine v pivot x

def trueFacetGraphCoefficients (a : (I → ℝ) →ᵃ[ℝ] ℝ) (pivot i : I) : ℝ :=
  if i=pivot then -(a 0)/a.linear (coordinateBasisVector pivot)
    else -a.linear (coordinateBasisVector i)/a.linear (coordinateBasisVector pivot)

theorem true_facet_graph_residual (a : (I → ℝ) →ᵃ[ℝ] ℝ) (pivot : I)
    (h : a.linear (coordinateBasisVector pivot)≠0) (x : I → ℝ) :
    a.linear (coordinateBasisVector pivot) *
      facetResidual (trueFacetGraphCoefficients a pivot) pivot x=a x := by
  let c := a.linear (coordinateBasisVector pivot)
  let w := trueFacetGraphCoefficients a pivot
  change c * (x pivot-(w pivot+∑ i,(if i=pivot then 0 else w i)*x i))=a x
  have hw : c*w pivot= -(a 0) := by
    simp only [w,trueFacetGraphCoefficients,if_pos rfl]
    change c*(-a 0/c)= -a 0
    field_simp [h] <;> ring
  have hs : c*(∑ i,(if i=pivot then 0 else w i)*x i) =
      -(∑ i,(if i=pivot then 0 else a.linear (coordinateBasisVector i))*x i) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i=pivot
    · simp [hi]
    · simp only [if_neg hi,w,trueFacetGraphCoefficients]
      change c * ((-a.linear (coordinateBasisVector i)/c)*x i) =
        -(a.linear (coordinateBasisVector i)*x i)
      field_simp [h] <;> ring
  have ha : a.linear x=c*x pivot+∑ i,(if i=pivot then 0 else a.linear (coordinateBasisVector i))*x i := by
    calc
      a.linear x = a.linear (∑ i,x i • coordinateBasisVector i) :=
        congrArg (fun w ↦ a.linear w) (coordinate_expansion x).symm
      _ = ∑ i,a.linear (coordinateBasisVector i)*x i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by
        rw [show c*x pivot=(∑ i,if i=pivot then a.linear (coordinateBasisVector i)*x i else 0) by
          simp [c],← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i=pivot <;> simp [hi]
  rw [mul_sub,mul_add,hw,hs,affine_eq_base_add_linear a x,ha]
  ring

theorem facet_fit_of_true_crossings (a : (I → ℝ) →ᵃ[ℝ] ℝ) (pivot : I)
    (hp : a.linear (coordinateBasisVector pivot)≠0) (z : I → I → ℝ)
    (hz : ∀ j, a (z j)=0) (hdet : (facetDesignMatrix z pivot).det≠0) :
    fitCoefficients (observedFacetFitData z pivot)=trueFacetGraphCoefficients a pivot := by
  let M := facetDesignMatrix z pivot
  let w := trueFacetGraphCoefficients a pivot
  have hf : M *ᵥ fitCoefficients (observedFacetFitData z pivot)=fun i ↦ z i pivot :=
    normalized_fit_exact (observedFacetFitData z pivot) hdet
  have hw : M *ᵥ w=fun i ↦ z i pivot := by
    funext j
    rw [facetDesignMatrix_mulVec]
    have H := true_facet_graph_residual a pivot hp (z j)
    rw [hz] at H
    have HE := (mul_eq_zero.mp H).resolve_left hp
    unfold facetResidual at HE
    exact (sub_eq_zero.mp HE).symm
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.mpr hdet))
  exact hinj (hf.trans hw.symm)

theorem facetResidual_uniform_error (v w : I → ℝ) (pivot : I) (x : I → ℝ)
    (hx : (∀ i, 0≤x i) ∧ (∑ i,x i)≤1) :
    |facetResidual v pivot x-facetResidual w pivot x| ≤ 2*‖v-w‖ := by
  let δ := ‖v-w‖
  have hδ : 0≤δ := norm_nonneg _
  have hb (i : I) : |v i-w i|≤δ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (v-w) i
  have hsum : |∑ i,(if i=pivot then 0 else v i-w i)*x i|≤δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i,δ*x i := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (hx.1 i)]
        apply mul_le_mul_of_nonneg_right _ (hx.1 i)
        by_cases hi : i=pivot
        · simp [hi,hδ]
        · simpa [hi] using hb i
      _ = δ*(∑ i,x i) := (Finset.mul_sum _ _ _).symm
      _ ≤ δ := by simpa using mul_le_mul_of_nonneg_left hx.2 hδ
  have hEq : facetResidual v pivot x-facetResidual w pivot x =
      -(v pivot-w pivot + ∑ i,(if i=pivot then 0 else v i-w i)*x i) := by
    change (x pivot-(v pivot+∑ i,(if i=pivot then 0 else v i)*x i))-
      (x pivot-(w pivot+∑ i,(if i=pivot then 0 else w i)*x i))=_
    have he : (∑ i,(if i=pivot then 0 else v i-w i)*x i)=
        (∑ i,(if i=pivot then 0 else v i)*x i)-(∑ i,(if i=pivot then 0 else w i)*x i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i=pivot
      · simp [hi]
      · simp only [if_neg hi,sub_mul]
    rw [he]
    ring
  rw [hEq,abs_neg]
  linarith [(abs_add_le (v pivot-w pivot) (∑ i,(if i=pivot then 0 else v i-w i)*x i)),hb pivot,hsum]

theorem fit_orientation_sign_safe (v w : I → ℝ) (pivot : I) (seed : I → ℝ)
    (hseed : (∀ i, 0≤seed i) ∧ (∑ i,seed i)≤1)
    (h : 2*‖v-w‖ < |facetResidual w pivot seed|) :
    (0 < facetResidual v pivot seed ↔ 0 < facetResidual w pivot seed) ∧
    facetResidual v pivot seed ≠ 0 := by
  have hE := abs_le.mp (facetResidual_uniform_error v w pivot seed hseed)
  by_cases hw : 0 ≤ facetResidual w pivot seed
  · rw [abs_of_nonneg hw] at h
    have hV : 0 < facetResidual v pivot seed := by linarith [hE.1]
    have hW : 0 < facetResidual w pivot seed := lt_of_le_of_lt (by positivity) h
    exact ⟨⟨fun _ ↦ hW,fun _ ↦ hV⟩,hV.ne'⟩
  · rw [abs_of_neg (lt_of_not_ge hw)] at h
    have hV : facetResidual v pivot seed<0 := by linarith [hE.2]
    exact ⟨⟨fun hh ↦ False.elim (not_lt_of_ge hV.le hh),fun hh ↦ False.elim (hw hh.le)⟩,hV.ne⟩

#print axioms true_facet_graph_residual
#print axioms facet_fit_of_true_crossings
#print axioms facetResidual_uniform_error
#print axioms fit_orientation_sign_safe

end
end JointPriorBiasPersuasion
