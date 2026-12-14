import MathProofs.WassersteinChartEnergyIdentification
import MathProofs.WassersteinFlatChartGeometry

/-! Coordinates of the actual transformed flux. The graph slope
coefficients are constant in the flat vertical direction. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ

def graphSlopeAt (i : Fin (d+1)) (g : X → ℝ) (x : E) : X :=
  gradient g (graphHorizontal i x)

theorem graphChart_coefficient_vector (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    (x w : E) :
    let C := euclideanGraphChart i g gs.continuous
    let A := rellichVerticalSplit i
    chartEnergyCoefficient C x w = A (flatGraphCoefficient (graphSlopeAt i g x) (A.symm w)) := by
  let C := euclideanGraphChart i g gs.continuous
  let A := rellichVerticalSplit i
  change chartEnergyCoefficient C x w = A (flatGraphCoefficient (graphSlopeAt i g x) (A.symm w))
  apply ext_inner_right ℝ
  intro y
  let v := A.symm w
  let j := A.symm y
  rw [show w = A v from (A.apply_symm_apply w).symm,show y = A j from (A.apply_symm_apply y).symm,
    A.symm_apply_apply,graphChart_coefficient_explicit i gs x v j,rellichVerticalSplit_inner i]
  rfl

theorem graphChart_coefficient_vert_coord (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    (x w : E) :
    let q := graphSlopeAt i g x
    chartEnergyCoefficient (euclideanGraphChart i g gs.continuous) x w i =
      (1+‖q‖^2)*w i - ∑ j : Fin d, q j * w (i.succAbove j) := by
  let q := graphSlopeAt i g x
  change chartEnergyCoefficient (euclideanGraphChart i g gs.continuous) x w i = _
  rw [graphChart_coefficient_vector i gs x w,rellichVerticalSplit_coord_i]
  simp only [flatGraphCoefficient,rellichVerticalSplit_snd_coord,PiLp.inner_apply,RCLike.inner_apply,
    conj_trivial,rellichVerticalSplit_fst_coord]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem graphChart_coefficient_horiz_coord (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    (x w : E) (j : Fin d) :
    chartEnergyCoefficient (euclideanGraphChart i g gs.continuous) x w (i.succAbove j) =
      w (i.succAbove j) - w i * graphSlopeAt i g x j := by
  rw [graphChart_coefficient_vector i gs x w,rellichVerticalSplit_coord_succAbove]
  simp [flatGraphCoefficient,rellichVerticalSplit_fst_coord,rellichVerticalSplit_snd_coord]

theorem graphSlopeAt_smooth (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (graphSlopeAt i g) :=
  ((InnerProductSpace.toDual ℝ X).symm.contDiff.comp
    (gs.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞))).comp (graphHorizontal i).contDiff

theorem graphSlopeAt_vertical_derivative_zero (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) (x : E) :
    fderiv ℝ (graphSlopeAt i g) x (graphVertical i) = 0 := by
  have s : ContDiff ℝ ∞ (gradient g) :=
    (InnerProductSpace.toDual ℝ X).symm.contDiff.comp
      (gs.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞))
  change fderiv ℝ ((gradient g) ∘ graphHorizontal i) x (graphVertical i) = 0
  rw [fderiv_comp x (s.differentiable (by simp) _) (graphHorizontal i).differentiableAt,
    ContinuousLinearMap.comp_apply,(graphHorizontal i).fderiv]
  have h : graphHorizontal i (graphVertical i) = 0 := by
    change ((rellichVerticalSplit i).symm (rellichVerticalSplit i (0,1))).1 = 0
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [h,map_zero]

#print axioms graphChart_coefficient_vert_coord
#print axioms graphChart_coefficient_horiz_coord
#print axioms graphSlopeAt_vertical_derivative_zero
end
end WassersteinHarmonicMapUniqueness
