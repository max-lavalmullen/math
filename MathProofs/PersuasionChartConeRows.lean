import MathProofs.PersuasionRationalStrictContraction
import MathProofs.PersuasionLearnedDirectCompact

/-! Homogenize the rational learned chart inequalities in the
`d+1` actual likelihood coordinates. Zero message columns satisfy the
same homogeneous rows without any division or strict-positivity test. -/
namespace JointPriorBiasPersuasion
open Set Matrix
variable {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

def homogenizeChartRow (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (j : J) (i : Fin (d+1)) : ℚ :=
  Fin.cases (-b j) (fun k ↦ A j k-b j) i

theorem homogenizeChartRow_sum (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (j : J) (x : Fin (d+1) → ℝ) :
    (∑ i, (homogenizeChartRow A b j i:ℝ)*x i) =
      rationalRowsReal A j (forgetLikelihoodCoordinate x)-(b j:ℝ)*columnTotal x := by
  rw [Fin.sum_univ_succ]
  unfold columnTotal
  rw [Fin.sum_univ_succ]
  simp only [homogenizeChartRow,Fin.cases_zero,Fin.cases_succ,Rat.cast_neg,Rat.cast_sub,
    rationalRowsReal_eq,Matrix.mulVec,dotProduct,Matrix.map_apply,
    forgetLikelihoodCoordinate]
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hCast (k : Fin d) : (Rat.castHom ℝ) (A j k)=(A j k:ℝ) := rfl
  simp only [hCast]
  ring

theorem normalized_forget_linear (A : Matrix J (Fin d) ℚ) (j : J) (x : Fin (d+1) → ℝ) :
    rationalRowsReal A j (forgetLikelihoodCoordinate (normalizedColumn x))=
      rationalRowsReal A j (forgetLikelihoodCoordinate x)/columnTotal x := by
  have h : forgetLikelihoodCoordinate (normalizedColumn x) =
      (columnTotal x)⁻¹ • forgetLikelihoodCoordinate x := by
    funext i
    change x i.succ/columnTotal x=(columnTotal x)⁻¹*x i.succ
    ring
  rw [h,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem homogenizeChartRows_iff (A : Matrix J (Fin d) ℚ) (b : J → ℚ)
    (Q : Set (Fin d → ℝ)) (hQ : Q=rationalPolytope A b)
    (x : Fin (d+1) → ℝ) (hx : ∀ i,0≤x i) :
    (∀ j, (∑ i,(homogenizeChartRow A b j i:ℝ)*x i)≤0) ↔
      columnTotal x=0 ∨ normalizedColumn x∈liftLikelihoodCoordinates '' Q := by
  have hcn : 0≤columnTotal x := columnTotal_nonneg hx
  by_cases hzero : columnTotal x=0
  · have hz : x=0 := columnTotal_eq_zero_forces_zero hx hzero
    simp [hz,columnTotal]
  · have hp := lt_of_le_of_ne hcn (Ne.symm hzero)
    simp only [hzero,false_or]
    have hN : normalizedColumn x ∈ likelihoodSimplex (Fin (d+1)) := by
      refine ⟨fun i ↦ div_nonneg (hx i) hp.le,?_⟩
      change (∑ i,x i/columnTotal x)=1
      rw [← Finset.sum_div]
      exact div_self hp.ne' 
    have e : normalizedColumn x∈liftLikelihoodCoordinates '' Q ↔
        forgetLikelihoodCoordinate (normalizedColumn x)∈Q := by
      constructor
      · rintro ⟨z,hz,he⟩
        rwa [← he,forget_lift_likelihood]
      · intro hz
        exact ⟨_,hz,lift_forget_likelihood _ hN.2⟩
    rw [e,hQ]
    change (∀ j, (∑ i,(homogenizeChartRow A b j i:ℝ)*x i)≤0) ↔
      ∀ j, rationalRowsReal A j (forgetLikelihoodCoordinate (normalizedColumn x))≤(b j:ℝ)
    apply forall_congr' 
    intro j
    rw [homogenizeChartRow_sum]
    change _ - (b j:ℝ)*columnTotal x≤0 ↔ rationalRowsReal A j
      (forgetLikelihoodCoordinate (normalizedColumn x))≤(b j:ℝ)
    rw [normalized_forget_linear,div_le_iff₀ hp,sub_nonpos]

#print axioms homogenizeChartRow_sum
#print axioms homogenizeChartRows_iff
end JointPriorBiasPersuasion
