import MathProofs.WassersteinFlatRellichPolynomial
import MathProofs.WassersteinLocalizedGreenRellichFields

/-! The actual projected Green and Rellich fields, written in terms of
the flattened gradient whose strong traces have been checked. -/
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "E" => SourceEuclidean (d+1)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

theorem euclideanGraphChart_at_split (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g)
    (z : P) :
    euclideanGraphChart i g gc (rellichVerticalSplit i z) = flatChart i g gc z := by
  let A := rellichVerticalSplit i
  change A ((A.symm (A z)).1,(A.symm (A z)).2+g (A.symm (A z)).1) = A (z.1,z.2+g z.1)
  rw [A.symm_apply_apply]

theorem flatPhysicalFlux_second (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g)
    {F : E → E} (z : P) :
    (flatPhysicalFlux i g F z).2 =
      graphPoissonProjected (gradient g z.1) ((rellichVerticalSplit i).symm (F (flatChart i g gc z))) := by
  unfold flatPhysicalFlux graphShearFlux graphPoissonProjected
  rw [gradient_inner_eq_fderiv]
  rfl

theorem physical_gradient_from_flat_split (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) {u : E → ℝ} (z : P)
    (ud : DifferentiableAt ℝ u (flatChart i g gs.continuous z)) :
    let A := rellichVerticalSplit i
    let C := euclideanGraphChart i g gs.continuous
    let w := A.symm (gradient (u ∘ C) (A z))
    gradient u (flatChart i g gs.continuous z) =
      A (w.1-w.2 • gradient g z.1,w.2) := by
  let T := flatChart i g gs.continuous
  let A := rellichVerticalSplit i
  let C := euclideanGraphChart i g gs.continuous
  let w := A.symm (gradient (u ∘ C) (A z))
  change gradient u (T z) = A (w.1-w.2 • gradient g z.1,w.2)
  have hCT : C (A z) = T z := euclideanGraphChart_at_split i gs.continuous z
  have Su := euclideanGraphChart_smooth i gs
  have F : A w = chartFiber C (A z) (gradient u (C (A z))) := by
    change A (A.symm (gradient (u ∘ C) (A z))) = _
    rw [A.apply_symm_apply]
    exact gradient_pullback_formula (Su.1.differentiable (by simp) _) (hCT.symm ▸ ud)
  have J := graphChart_inverse_adjoint_explicit i gs (A z) w
  change chartFiber C.symm (C (A z)) (A w) =
    A (w.1-w.2 • gradient g (graphHorizontal i (A z)),w.2) at J
  have H : graphHorizontal i (A z) = z.1 := by
    change (A.symm (A z)).1 = _
    rw [A.symm_apply_apply]
  rw [F,chartFiber_cancel C Su.1 Su.2,hCT,H] at J
  exact J

theorem flat_cutoffRellich_second (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) {u χ : E → ℝ} (z : P)
    (ud : DifferentiableAt ℝ u (flatChart i g gs.continuous z)) :
    let A := rellichVerticalSplit i
    let C := euclideanGraphChart i g gs.continuous
    let T := flatChart i g gs.continuous
    let w := A.symm (gradient (u ∘ C) (A z))
    (flatPhysicalFlux i g (cutoffRellichField u χ (graphVertical i)) z).2 =
      χ (T z)*(‖w.1‖^2-(1+‖gradient g z.1‖^2)*w.2^2) := by
  let A := rellichVerticalSplit i
  let C := euclideanGraphChart i g gs.continuous
  let T := flatChart i g gs.continuous
  let w := A.symm (gradient (u ∘ C) (A z))
  let v := A (w.1-w.2 • gradient g z.1,w.2)
  have eg : gradient u (T z) = v := physical_gradient_from_flat_split i gs z ud
  rw [flatPhysicalFlux_second i gs.continuous z]
  change graphPoissonProjected (gradient g z.1)
    (A.symm (χ (T z) • euclideanRellichQuadratic (gradient u (T z)) (A (0,1)))) = _
  rw [eg,map_smul]
  have l (k : ℝ) (q : X) (p : P) : graphPoissonProjected q (k • p) = k*graphPoissonProjected q p := by
    change k*p.2-inner ℝ q (k • p.1) = _
    rw [real_inner_smul_right]
    unfold graphPoissonProjected
    ring
  rw [l,graphProjected_rellich_diagonal i (gradient g z.1) w.1 w.2]

theorem flat_greenTest_second (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) {u f : E → ℝ} (z : P)
    (ud : DifferentiableAt ℝ u (flatChart i g gs.continuous z)) :
    let A := rellichVerticalSplit i
    let C := euclideanGraphChart i g gs.continuous
    let T := flatChart i g gs.continuous
    let w := A.symm (gradient (u ∘ C) (A z))
    (flatPhysicalFlux i g (greenTestField u f) z).2 =
      u (T z)*(flatPhysicalFlux i g (gradient f) z).2 -
      f (T z)*((1+‖gradient g z.1‖^2)*w.2-inner ℝ (gradient g z.1) w.1) := by
  let A := rellichVerticalSplit i
  let C := euclideanGraphChart i g gs.continuous
  let T := flatChart i g gs.continuous
  let q := gradient g z.1
  let w := A.symm (gradient (u ∘ C) (A z))
  have eg : gradient u (T z) = A (w.1-w.2 • q,w.2) :=
    physical_gradient_from_flat_split i gs z ud
  change (flatPhysicalFlux i g (greenTestField u f) z).2 =
    u (T z)*(flatPhysicalFlux i g (gradient f) z).2-f (T z)*((1+‖q‖^2)*w.2-inner ℝ q w.1)
  rw [flatPhysicalFlux_second i gs.continuous z,flatPhysicalFlux_second i gs.continuous z]
  change graphPoissonProjected q (A.symm (u (T z) • gradient f (T z) - f (T z) • gradient u (T z))) =
    u (T z)*graphPoissonProjected q (A.symm (gradient f (T z)))-f (T z)*((1+‖q‖^2)*w.2-inner ℝ q w.1)
  rw [map_sub,map_smul,map_smul,eg,A.symm_apply_apply]
  unfold graphPoissonProjected
  change (u (T z)*(A.symm (gradient f (T z))).2-f (T z)*w.2) -
      inner ℝ q (u (T z) • (A.symm (gradient f (T z))).1 - f (T z) • (w.1-w.2 • q)) = _
  simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

#print axioms flat_cutoffRellich_second
#print axioms flat_greenTest_second
end
end WassersteinHarmonicMapUniqueness
