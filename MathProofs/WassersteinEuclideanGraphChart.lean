import MathProofs.WassersteinDirichletWeakTransport
import MathProofs.WassersteinRellichEuclideanSplit

/-! Express the smooth graph shear on the genuine Euclidean Hilbert
coordinates, so the transformed Dirichlet graph is the ordinary one. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (volume : Measure P)

def graphHorizontal (i : Fin (d+1)) : E →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ X ℝ).comp ((rellichVerticalSplit i).symm : E →L[ℝ] P)

def graphVertical (i : Fin (d+1)) : E := rellichVerticalSplit i (0,1)

def euclideanGraphChart (i : Fin (d+1)) (g : X → ℝ) (gc : Continuous g) : E ≃ₜ E :=
  ((rellichVerticalSplit i).symm.toHomeomorph.trans (smoothGraphShear g gc)).trans
    (rellichVerticalSplit i).toHomeomorph

theorem euclideanGraphChart_apply (i : Fin (d+1)) (g : X → ℝ) (gc : Continuous g)
    (x : E) : euclideanGraphChart i g gc x = x + g (graphHorizontal i x) • graphVertical i := by
  let A := rellichVerticalSplit i
  change A (((A.symm x).1), (A.symm x).2 + g ((A.symm x).1)) =
    x + g ((A.symm x).1) • A (0,1)
  calc
    _ = A (A.symm x + g ((A.symm x).1) • ((0,1) : P)) := 
      congrArg A (by ext <;> simp)
    _ = _ := by rw [A.map_add,A.map_smul,A.apply_symm_apply]

theorem euclideanGraphChart_inverse_apply (i : Fin (d+1)) (g : X → ℝ) (gc : Continuous g)
    (x : E) : (euclideanGraphChart i g gc).symm x = x - g (graphHorizontal i x) • graphVertical i := by
  let A := rellichVerticalSplit i
  change A (((A.symm x).1), (A.symm x).2 - g ((A.symm x).1)) =
    x - g ((A.symm x).1) • A (0,1)
  calc
    _ = A (A.symm x - g ((A.symm x).1) • ((0,1) : P)) := 
      congrArg A (by ext <;> simp)
    _ = _ := by rw [A.map_sub,A.map_smul,A.apply_symm_apply]

theorem euclideanGraphChart_measure (i : Fin (d+1)) (g : X → ℝ) (gc : Continuous g) :
    MeasurePreserving (euclideanGraphChart i g gc) ℒ ℒ := by
  have h := rellichVerticalSplit_preserving i
  have hi : MeasurePreserving (rellichVerticalSplit i).symm ℒ ν :=
    MeasurePreserving.symm (rellichVerticalSplit i).toHomeomorph.toMeasurableEquiv h
  exact h.comp ((graphShear_measurePreserving volume gc.measurable).comp hi)

theorem euclideanGraphChart_smooth (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (euclideanGraphChart i g gs.continuous : E → E) ∧
      ContDiff ℝ ∞ ((euclideanGraphChart i g gs.continuous).symm : E → E) := by
  constructor
  · rw [show (euclideanGraphChart i g gs.continuous : E → E) = _ from funext (euclideanGraphChart_apply i g gs.continuous)]
    exact contDiff_id.add ((gs.comp (graphHorizontal i).contDiff).smul contDiff_const)
  · rw [show ((euclideanGraphChart i g gs.continuous).symm : E → E) = _ from funext (euclideanGraphChart_inverse_apply i g gs.continuous)]
    exact contDiff_id.sub ((gs.comp (graphHorizontal i).contDiff).smul contDiff_const)

def euclideanGraphRankOne (i : Fin (d+1)) (g : X → ℝ) (x : E) : E →L[ℝ] E :=
  (((fderiv ℝ g (graphHorizontal i x)).comp (graphHorizontal i))).smulRight (graphVertical i)

theorem euclideanGraphChart_derivatives (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g) (x : E) :
    fderiv ℝ (euclideanGraphChart i g gs.continuous : E → E) x =
      ContinuousLinearMap.id ℝ E + euclideanGraphRankOne i g x ∧
    fderiv ℝ ((euclideanGraphChart i g gs.continuous).symm : E → E) x =
      ContinuousLinearMap.id ℝ E - euclideanGraphRankOne i g x := by
  have q := (gs.differentiable (by simp) (graphHorizontal i x)).hasFDerivAt.comp x
    (graphHorizontal i).hasFDerivAt
  have a := q.smul_const (graphVertical i)
  refine ⟨?_,?_⟩
  · rw [show (euclideanGraphChart i g gs.continuous : E → E) = _ from funext (euclideanGraphChart_apply i g gs.continuous)]
    exact ((hasFDerivAt_id x).add a).fderiv
  · rw [show ((euclideanGraphChart i g gs.continuous).symm : E → E) = _ from funext (euclideanGraphChart_inverse_apply i g gs.continuous)]
    exact ((hasFDerivAt_id x).sub a).fderiv

theorem euclideanGraphChart_bounded_derivatives (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    ∃ B : ℝ, (∀ x, ‖fderiv ℝ (euclideanGraphChart i g gs.continuous : E → E) x‖ ≤ B) ∧
      (∀ x, ‖fderiv ℝ ((euclideanGraphChart i g gs.continuous).symm : E → E) x‖ ≤ B) := by
  let B := ‖ContinuousLinearMap.id ℝ E‖ +
    L * ‖graphHorizontal i‖ * ‖graphVertical i‖
  have N (x : E) : ‖euclideanGraphRankOne i g x‖ ≤ L * ‖graphHorizontal i‖ * ‖graphVertical i‖ := by
    unfold euclideanGraphRankOne
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))) (norm_nonneg _)
  refine ⟨B,fun x => ?_,fun x => ?_⟩
  · rw [(euclideanGraphChart_derivatives i gs x).1]
    exact (norm_add_le _ _).trans (add_le_add_left (N x) _)
  · rw [(euclideanGraphChart_derivatives i gs x).2]
    exact (norm_sub_le _ _).trans (add_le_add_left (N x) _)

#print axioms euclideanGraphChart_bounded_derivatives
#print axioms euclideanGraphChart_measure
end
end WassersteinHarmonicMapUniqueness
