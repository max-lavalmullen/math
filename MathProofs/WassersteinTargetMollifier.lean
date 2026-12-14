import MathProofs.WassersteinEuclideanTarget

/-! Coordinate version of the paper's smooth target projection family.
Approximation on the prescribed trace is in the same Euclidean target
norm as the action. -/
open Set ContinuousLinearMap MeasureTheory
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem compact_convex_coordinate_mollifier {q : ℕ} {D : Set (Coord q)}
    (hn : D.Nonempty) (hc : IsCompact D) (hD : Convex ℝ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Coord q → Coord q, ContDiff ℝ ∞ Q ∧ (∀ y, Q y ∈ D) ∧
      (∃ M : ℝ, ∀ y, ‖fderiv ℝ Q y‖ ≤ M) ∧
      (∀ y w, (∑ j : Fin q,(fderiv ℝ Q y w j)^2) ≤ ∑ j : Fin q,(w j)^2) ∧
      (∀ y ∈ D, ‖(euclideanCoordinates q).symm (Q y-y)‖ ≤ ε) := by
  let A := euclideanCoordinates q
  let C := A ⁻¹' D
  have e : C = A.symm '' D := by
    ext z
    constructor
    · intro h
      exact ⟨A z,h,A.symm_apply_apply z⟩
    · rintro ⟨y,hy,rfl⟩
      simpa [C] using hy
  have cc : IsCompact C := e ▸ hc.image A.symm.continuous
  have nn : C.Nonempty := e ▸ hn.image A.symm
  have cv : Convex ℝ C := hD.linear_preimage A.toLinearMap
  let P := convexTargetProjection nn cc.isComplete cv
  have hP : ∀ y, P y ∈ C := convexTargetProjection_mem nn cc.isComplete cv
  have hL : LipschitzWith 1 P := convexTargetProjection_lipschitz nn cc.isComplete cv
  obtain ⟨R,hR,hRange,hLip,hErr,_⟩ := convex_target_smooth_approx cv cc.isClosed hP hL hε
  let Q := euclideanTargetInCoords R
  have hQ : ContDiff ℝ ∞ Q :=
    A.toContinuousLinearMap.contDiff.comp (hR.comp A.symm.toContinuousLinearMap.contDiff)
  have hDiff : Differentiable ℝ R := hR.differentiable (by simp)
  obtain ⟨M,_,hM⟩ := euclideanTargetInCoords_fderiv_bound hDiff hLip
  refine ⟨Q,hQ,fun y ↦ hRange (A.symm y),⟨M,hM⟩,euclideanTargetInCoords_kinetic_contraction hDiff hLip,?_⟩
  intro y hy
  have hY : A.symm y ∈ C := by simpa [C] using hy
  have E : A.symm (Q y-y) = R (A.symm y)-P (A.symm y) := by
    have n : P (A.symm y) = A.symm y := convexTargetProjection_on_set nn cc.isComplete cv hY
    rw [map_sub,n]
    simp [Q,euclideanTargetInCoords,A]
  rw [E]
  exact hErr (A.symm y)

#print axioms compact_convex_coordinate_mollifier
end
end WassersteinHarmonicMapUniqueness
