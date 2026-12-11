import MathProofs.PersuasionFacetPatchDimension
import MathProofs.PersuasionFacetFit

/-! Interpolation matrices for facet fitting: a coordinate with nonzero
true normal turns the zero plane into a graph over the other coordinates.
A family spanning that plane makes the affine design determinant nonzero. -/
namespace JointPriorBiasPersuasion
open Set Metric Matrix
open scoped Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def coordinateBasisVector (i : I) : I → ℝ :=
  Pi.single i 1

theorem coordinate_expansion (x : I → ℝ) :
    (∑ i,x i • coordinateBasisVector i)=x := by
  classical
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,coordinateBasisVector]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

theorem affine_linear_nonzero_coordinate (a : (I → ℝ) →ᵃ[ℝ] ℝ) (ha : a.linear≠0) :
    ∃ j, a.linear (coordinateBasisVector j)≠0 := by
  classical
  by_contra! H
  apply ha
  apply LinearMap.ext
  intro x
  change a.linear x=0
  calc
    a.linear x = a.linear (∑ i,x i • coordinateBasisVector i) := by rw [coordinate_expansion]
    _ = 0 := by simp [map_sum,H]

def facetDesignMatrix (z : I → I → ℝ) (pivot : I) : Matrix I I ℝ :=
  Matrix.of fun j i ↦ if i=pivot then 1 else z j i

def maskedFitLinear (v : I → ℝ) (pivot : I) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i,(if i=pivot then 0 else v i)*x i
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def maskedFitAffine (v : I → ℝ) (pivot : I) : (I → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := v pivot+maskedFitLinear v pivot x
  linear := maskedFitLinear v pivot
  map_vadd' x w := by
    change v pivot+maskedFitLinear v pivot (w+x)=
      maskedFitLinear v pivot w+(v pivot+maskedFitLinear v pivot x)
    rw [map_add]
    ring

theorem maskedFitLinear_basis (v : I → ℝ) (pivot i : I) :
    maskedFitLinear v pivot (coordinateBasisVector i) = if i=pivot then 0 else v i := by
  unfold maskedFitLinear coordinateBasisVector
  change (∑ j,(if j=pivot then 0 else v j)*((Pi.single i (1:ℝ) : I → ℝ) j))=_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem facetDesignMatrix_mulVec (z : I → I → ℝ) (v : I → ℝ) (pivot j : I) :
    (facetDesignMatrix z pivot *ᵥ v) j=maskedFitAffine v pivot (z j) := by
  change (∑ i,(if i=pivot then 1 else z j i)*v i)=
    v pivot+∑ i,(if i=pivot then 0 else v i)*z j i
  rw [show v pivot=(∑ i,if i=pivot then v i else 0) by simp,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i=pivot <;> simp [h,mul_comm]

theorem facet_design_from_spanning_points_nonsingular
    (a : (I → ℝ) →ᵃ[ℝ] ℝ) (pivot : I)
    (hpivot : a.linear (coordinateBasisVector pivot)≠0)
    (p : I → ℝ) (hp : a p=0) (z : I → I → ℝ)
    (hz : affineSpan ℝ (Set.range z)=affineZeroPlane a) :
    (facetDesignMatrix z pivot).det≠0 := by
  classical
  intro hsing
  obtain ⟨v,hv,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hsing
  let b := maskedFitAffine v pivot
  have hzero : ∀ j, b (z j)=0 := by
    intro j
    have H := congrFun hm j
    rw [facetDesignMatrix_mulVec] at H
    exact H
  have Hspan : affineZeroPlane a ≤ affineZeroPlane b := by
    rw [← hz]
    apply affineSpan_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (mem_affineZeroPlane b _).2 (hzero j)
  have hbp : b p=0 := (mem_affineZeroPlane b _).1 (Hspan ((mem_affineZeroPlane a _).2 hp))
  have hBzero (w : I → ℝ) (hw : a.linear w=0) : b.linear w=0 := by
    have Ha := a.map_vadd' p w
    change a (w +ᵥ p)=a.linear w+a p at Ha
    have ha : a (w +ᵥ p)=0 := by rw [Ha,hw,hp,add_zero]
    have hb : b (w +ᵥ p)=0 := (mem_affineZeroPlane b _).1 (Hspan ((mem_affineZeroPlane a _).2 ha))
    have Hb := b.map_vadd' p w
    change b (w +ᵥ p)=b.linear w+b p at Hb
    rwa [Hb,hbp,add_zero] at hb
  have hcoef (i : I) (hi : i≠pivot) : v i=0 := by
    let c := a.linear (coordinateBasisVector i)/a.linear (coordinateBasisVector pivot)
    let w := coordinateBasisVector i-c • coordinateBasisVector pivot
    have hw : a.linear w=0 := by
      dsimp [w,c]
      rw [map_sub,map_smul,smul_eq_mul]
      field_simp [hpivot] <;> ring
    have hb := hBzero w hw
    change maskedFitLinear v pivot (coordinateBasisVector i-c • coordinateBasisVector pivot)=0 at hb
    rw [map_sub,map_smul,maskedFitLinear_basis,maskedFitLinear_basis,if_neg hi,if_pos rfl,smul_zero,sub_zero] at hb
    exact hb
  have hp0 : v pivot=0 := by
    change v pivot+(∑ i,(if i=pivot then 0 else v i)*p i)=0 at hbp
    have H : (∑ i,(if i=pivot then 0 else v i)*p i)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : i=pivot
      · simp [h]
      · simp [h,hcoef i h]
    rwa [H,add_zero] at hbp
  apply hv
  funext i
  by_cases h : i=pivot
  · simpa [h] using hp0
  · exact hcoef i h

theorem facet_design_det_continuous (pivot : I) :
    Continuous (fun z : I → I → ℝ ↦ (facetDesignMatrix z pivot).det) := by
  apply (det_contDiff_of_entries (fun z : I → I → ℝ ↦ facetDesignMatrix z pivot) ?_).continuous
  intro i j
  by_cases h : j=pivot
  · simpa [facetDesignMatrix,h] using (contDiff_const : ContDiff ℝ 1 (fun _ : I → I → ℝ ↦ (1:ℝ)))
  · change ContDiff ℝ 1 (fun z : I → I → ℝ ↦ if j=pivot then 1 else z i j)
    simp only [if_neg h]
    fun_prop

#print axioms affine_linear_nonzero_coordinate
#print axioms facet_design_from_spanning_points_nonsingular
#print axioms facet_design_det_continuous

end
end JointPriorBiasPersuasion
