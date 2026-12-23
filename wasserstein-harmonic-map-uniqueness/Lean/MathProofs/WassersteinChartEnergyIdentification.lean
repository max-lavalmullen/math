import MathProofs.WassersteinCanonicalGreenFlatDirichlet
import MathProofs.WassersteinFlatChartGeometry
import MathProofs.WassersteinFlattenedWeakCore

/-! Identify the Euclidean transported weak energy with the earlier
explicit block coefficient in projected graph coordinates. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ

set_option maxHeartbeats 1200000 in
theorem graphChart_inverse_adjoint_explicit (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) (x : E) (w : P) :
    let C := euclideanGraphChart i g gs.continuous
    let A := rellichVerticalSplit i
    chartFiber C.symm (C x) (A w) =
      A (w.1-w.2 • gradient g (graphHorizontal i x),w.2) := by
  let C := euclideanGraphChart i g gs.continuous
  let A := rellichVerticalSplit i
  let q := gradient g (graphHorizontal i x)
  change chartFiber C.symm (C x) (A w) = A (w.1-w.2 • q,w.2)
  apply ext_inner_right ℝ
  intro v
  let z := A.symm v
  rw [show v = A z by exact (A.apply_symm_apply v).symm]
  rw [chartFiber,adjoint_inner_left,euclideanGraphChart_inverse_derivative_at_image i gs x,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply]
  have H : graphHorizontal i (A z) = z.1 := by
    change (A.symm (A z)).1 = z.1
    rw [A.symm_apply_apply]
  have R : euclideanGraphRankOne i g x (A z) = A (0,inner ℝ q z.1) := by
    change ((fderiv ℝ g (graphHorizontal i x)) (graphHorizontal i (A z))) • A (0,1) = _
    rw [H,← gradient_inner_eq_fderiv,← A.map_smul]
    congr 1
    ext <;> simp [q]
  rw [R,← A.map_sub,rellichVerticalSplit_inner i,rellichVerticalSplit_inner i]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,inner_sub_left,real_inner_smul_left]
  ring

theorem graphChart_coefficient_explicit (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    (x : E) (w y : P) :
    let C := euclideanGraphChart i g gs.continuous
    let A := rellichVerticalSplit i
    inner ℝ (chartEnergyCoefficient C x (A w)) (A y) =
      flatPair (flatGraphCoefficient (gradient g (graphHorizontal i x)) w) y := by
  let C := euclideanGraphChart i g gs.continuous
  let A := rellichVerticalSplit i
  let q := gradient g (graphHorizontal i x)
  change inner ℝ (chartEnergyCoefficient C x (A w)) (A y) =
    flatPair (flatGraphCoefficient q w) y
  rw [chartEnergyCoefficient_inner,graphChart_inverse_adjoint_explicit i gs x,
    graphChart_inverse_adjoint_explicit i gs x,rellichVerticalSplit_inner i]
  simp only [flatPair,flatGraphCoefficient,inner_sub_right,inner_sub_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [real_inner_comm w.1 q]
  ring

#print axioms graphChart_inverse_adjoint_explicit
#print axioms graphChart_coefficient_explicit
end
end WassersteinHarmonicMapUniqueness
