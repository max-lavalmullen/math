import MathProofs.WassersteinChartCoefficientCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Bounds and vertical invariance for the scalar coefficients of the
actual graph-shifted weak equation. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)

def graphSlopeCoord (i : Fin (d+1)) (g : X → ℝ) (j : Fin d) (x : E) : ℝ :=
  graphSlopeAt i g x j

def graphVertCoeff (i : Fin (d+1)) (g : X → ℝ) (x : E) : ℝ :=
  1+‖graphSlopeAt i g x‖^2

theorem graphSlopeCoord_chain (i : Fin (d+1)) (g : X → ℝ) (j : Fin d) :
    graphSlopeCoord i g j = (innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ j)) ∘ graphSlopeAt i g := by
  funext x
  simp only [graphSlopeCoord,Function.comp_apply,innerSL_apply]
  rw [real_inner_comm (graphSlopeAt i g x),EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right]
  simp

theorem graphSlopeCoord_smooth (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g) (j : Fin d) :
    ContDiff ℝ ∞ (graphSlopeCoord i g j) := by
  rw [graphSlopeCoord_chain]
  exact (innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ j)).contDiff.comp (graphSlopeAt_smooth i gs)

theorem graphSlopeCoord_bounded (i : Fin (d+1)) {g : X → ℝ} {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (j : Fin d) :
    ∃ B : ℝ, ∀ x, ‖graphSlopeCoord i g j x‖ ≤ B := by
  let T := innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ j)
  refine ⟨‖T‖*L,?_⟩
  rw [graphSlopeCoord_chain]
  intro x
  change ‖T (graphSlopeAt i g x)‖ ≤ _
  refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  change ‖(InnerProductSpace.toDual ℝ X).symm (fderiv ℝ g (graphHorizontal i x))‖ ≤ L
  rw [LinearIsometryEquiv.norm_map]
  exact hL _

theorem graphSlopeCoord_deriv_bounded (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) {M : ℝ≥0} (lip : LipschitzWith M (fderiv ℝ g))
    (j : Fin d) (v : E) : ∃ B : ℝ, ∀ x, ‖fderiv ℝ (graphSlopeCoord i g j) x v‖ ≤ B := by
  let T := innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ j)
  let Q := (InnerProductSpace.toDual ℝ X).symm
  let H := graphHorizontal i
  have gl : LipschitzWith ((‖T‖₊ * 1) * (M * ‖H‖₊)) (graphSlopeCoord i g j) := by
    rw [graphSlopeCoord_chain]
    have J : LipschitzWith (M * ‖H‖₊) ((fderiv ℝ g) ∘ H) := lip.comp H.lipschitz
    have P : LipschitzWith 1 (Q : (X →L[ℝ] ℝ) → X) := Q.isometry.lipschitz
    change LipschitzWith _ ((T ∘ Q) ∘ ((fderiv ℝ g) ∘ H))
    exact (T.lipschitz.comp P).comp J
  let m : ℝ := ↑((‖T‖₊ * 1) * (M * ‖H‖₊))
  refine ⟨m*‖v‖,fun x => ?_⟩
  exact ((fderiv ℝ (graphSlopeCoord i g j) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ gl) (norm_nonneg _))

theorem graphSlopeCoord_vertical_zero (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) (j : Fin d) (x : E) :
    fderiv ℝ (graphSlopeCoord i g j) x (graphVertical i) = 0 := by
  let T := innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ j)
  rw [graphSlopeCoord_chain]
  change fderiv ℝ (T ∘ graphSlopeAt i g) x (graphVertical i) = 0
  rw [fderiv_comp x T.differentiableAt ((graphSlopeAt_smooth i gs).differentiable (by simp) x),
    ContinuousLinearMap.comp_apply,graphSlopeAt_vertical_derivative_zero i gs x,map_zero]

theorem graphVertCoeff_smooth (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (graphVertCoeff i g) := by
  let Q := graphSlopeAt i g
  have s := graphSlopeAt_smooth i gs
  have ec : graphVertCoeff i g = (fun x => 1+inner ℝ (Q x) (Q x)) := by
    funext x
    rw [graphVertCoeff,real_inner_self_eq_norm_sq]
  rw [ec]
  exact contDiff_const.add (s.inner ℝ s)

theorem graphVertCoeff_vertical_zero (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) (x : E) :
    fderiv ℝ (graphVertCoeff i g) x (graphVertical i) = 0 := by
  let Q := graphSlopeAt i g
  have s := graphSlopeAt_smooth i gs
  have ec : graphVertCoeff i g = (fun x => (1:ℝ)+inner ℝ (Q x) (Q x)) := by
    funext x
    rw [graphVertCoeff,real_inner_self_eq_norm_sq]
  rw [ec]
  have sd := s.differentiable (by simp) x
  have dI := ((sd.inner ℝ sd).hasFDerivAt.const_add (1:ℝ)).fderiv
  rw [dI,fderiv_inner_apply ℝ sd sd,graphSlopeAt_vertical_derivative_zero i gs x]
  simp

#print axioms graphSlopeCoord_bounded
#print axioms graphSlopeCoord_deriv_bounded
#print axioms graphVertCoeff_vertical_zero
end
end WassersteinHarmonicMapUniqueness
