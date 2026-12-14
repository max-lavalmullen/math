import MathProofs.WassersteinConvexProjectionSmooth
import MathProofs.WassersteinHarmonicMapUniqueness
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Pass between the coordinate topology used for measurable kernels and
the Euclidean norm used for kinetic energy. A Euclidean contraction is
not incorrectly asserted to be a contraction in the coordinate sup norm. -/
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def euclideanCoordinates (q : ℕ) : EuclideanSpace ℝ (Fin q) ≃L[ℝ] Coord q :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ↦ ℝ)

theorem euclideanCoordinates_norm_sq {q : ℕ} (z : Coord q) :
    ‖(euclideanCoordinates q).symm z‖^2 = ∑ j : Fin q, (z j)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  change ‖z j‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

def euclideanTargetInCoords {q : ℕ} (Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (y : Coord q) : Coord q :=
  euclideanCoordinates q (Q ((euclideanCoordinates q).symm y))

theorem euclideanTargetInCoords_fderiv {q : ℕ} {Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hQ : Differentiable ℝ Q) (y v : Coord q) :
    fderiv ℝ (euclideanTargetInCoords Q) y v =
      euclideanCoordinates q (fderiv ℝ Q ((euclideanCoordinates q).symm y)
        ((euclideanCoordinates q).symm v)) := by
  let A := euclideanCoordinates q
  have B : HasFDerivAt (fun z : Coord q ↦ Q (A.symm z))
      ((fderiv ℝ Q (A.symm y)).comp A.symm.toContinuousLinearMap) y :=
    (hQ (A.symm y)).hasFDerivAt.comp y (A.symm.toContinuousLinearMap.hasFDerivAt (x := y))
  have D : HasFDerivAt (euclideanTargetInCoords Q)
      (A.toContinuousLinearMap.comp ((fderiv ℝ Q (A.symm y)).comp A.symm.toContinuousLinearMap)) y :=
    (A.toContinuousLinearMap.hasFDerivAt (x := Q (A.symm y))).comp y B
  rw [D.fderiv]
  rfl

theorem euclideanTargetInCoords_kinetic_contraction {q : ℕ}
    {Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hQ : Differentiable ℝ Q) (hL : LipschitzWith 1 Q) (y v : Coord q) :
    (∑ j : Fin q, (fderiv ℝ (euclideanTargetInCoords Q) y v j)^2) ≤
      ∑ j : Fin q, (v j)^2 := by
  rw [← euclideanCoordinates_norm_sq, ← euclideanCoordinates_norm_sq,
    euclideanTargetInCoords_fderiv hQ, ContinuousLinearEquiv.symm_apply_apply]
  have h : ‖fderiv ℝ Q ((euclideanCoordinates q).symm y)‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using
      (norm_fderiv_le_of_lipschitz ℝ (x₀ := (euclideanCoordinates q).symm y) hL)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ((fderiv ℝ Q ((euclideanCoordinates q).symm y)).le_opNorm _).trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right h
      (norm_nonneg ((euclideanCoordinates q).symm v))))

theorem euclideanTargetInCoords_fderiv_bound {q : ℕ}
    {Q : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hQ : Differentiable ℝ Q) (hL : LipschitzWith 1 Q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖fderiv ℝ (euclideanTargetInCoords Q) y‖ ≤ M := by
  let A := euclideanCoordinates q
  let M := ‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro y
  have D : ‖fderiv ℝ Q (A.symm y)‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using (norm_fderiv_le_of_lipschitz ℝ (x₀ := A.symm y) hL)
  apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [M]; positivity)
  intro v
  rw [euclideanTargetInCoords_fderiv hQ]
  change ‖A (fderiv ℝ Q (A.symm y) (A.symm v))‖ ≤ _
  calc
    _ ≤ ‖A.toContinuousLinearMap‖ * ‖fderiv ℝ Q (A.symm y) (A.symm v)‖ :=
      A.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖A.toContinuousLinearMap‖ * ‖A.symm v‖ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((fderiv ℝ Q (A.symm y)).le_opNorm _).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right D (norm_nonneg (A.symm v)))
    _ ≤ ‖A.toContinuousLinearMap‖ * (‖A.symm.toContinuousLinearMap‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (A.symm.toContinuousLinearMap.le_opNorm v) (norm_nonneg _)
    _ = _ := by dsimp [M]; ring

#print axioms euclideanTargetInCoords_kinetic_contraction
end
end WassersteinHarmonicMapUniqueness
