import MathProofs.WassersteinFlattenedHarmonicEquation

/-! The vertical coefficient is independent of height and at least one.
    The interior flattened equation therefore solves for the missing pure
    normal derivative after the tangential and mixed derivatives are known. -/
open InnerProductSpace ContinuousLinearMap
open scoped ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ

set_option maxHeartbeats 1450000 in
theorem flattened_flux_vertical_derivative {q : X → X} {v : P → P} {z : P}
    (hq : DifferentiableAt ℝ q z.1) (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ (fun y : P => (flatGraphCoefficient (q y.1) (v y)).2) z (0,1) =
      (1+‖q z.1‖^2)*(fderiv ℝ v z (0,1)).2 -
        inner ℝ (q z.1) (fderiv ℝ v z (0,1)).1 := by
  let line (s : ℝ) : P := (z.1,z.2+s)
  have lineD : HasDerivAt line (0,1) 0 := by
    simpa only [zero_add] using (hasDerivAt_const (0:ℝ) z.1).prodMk
      ((hasDerivAt_id (0:ℝ)).const_add z.2)
  have he : line 0 = z := by simp [line]
  have hv' : HasFDerivAt v (fderiv ℝ v z) (line 0) := he.symm ▸ hv.hasFDerivAt
  have wd : HasDerivAt (v ∘ line) (fderiv ℝ v z (0,1)) 0 := hv'.comp_hasDerivAt 0 lineD
  let G (y : P) := (flatGraphCoefficient (q y.1) (v y)).2
  have Q : DifferentiableAt ℝ (fun y : P => q y.1) z := hq.comp z differentiableAt_fst
  have QN : DifferentiableAt ℝ (fun y : P => ‖q y.1‖^2) z := by
    rw [show (fun y : P => ‖q y.1‖^2) = fun y => inner ℝ (q y.1) (q y.1) by
      funext y; rw [real_inner_self_eq_norm_sq]]
    exact Q.inner ℝ Q
  have Gd : DifferentiableAt ℝ G z :=
    (((differentiableAt_const (1:ℝ)).add QN).mul hv.snd).sub (Q.inner ℝ hv.fst)
  have Gd' : HasFDerivAt G (fderiv ℝ G z) (line 0) := he.symm ▸ Gd.hasFDerivAt
  have Gc : HasDerivAt (G ∘ line) (fderiv ℝ G z (0,1)) 0 := Gd'.comp_hasDerivAt 0 lineD
  have GG : HasDerivAt (G ∘ line)
      ((1+‖q z.1‖^2)*(fderiv ℝ v z (0,1)).2-inner ℝ (q z.1) (fderiv ℝ v z (0,1)).1) 0 := by
    have w₂ : HasDerivAt (fun t => (v (line t)).2) (fderiv ℝ v z (0,1)).2 0 := wd.snd
    have w₁ : HasDerivAt (fun t => (v (line t)).1) (fderiv ℝ v z (0,1)).1 0 := wd.fst
    have h1 := w₂.const_mul (1+‖q z.1‖^2)
    let L := (InnerProductSpace.toDual ℝ X) (q z.1)
    have h2 := L.hasFDerivAt.comp_hasDerivAt 0 w₁
    simpa only [G,line,Function.comp_def,flatGraphCoefficient,L,toDual_apply] using h1.sub h2
  exact Gc.unique GG

theorem flattened_harmonic_recovers_pure_normal (i : Fin (d+1))
    {g : X → ℝ} {u : E → ℝ} (gs : ContDiff ℝ 2 g) (us : ContDiff ℝ 2 u) (z : P)
    (h : Δ u (rellichVerticalSplit i (z.1,z.2+g z.1)) = 0)
    (vd : DifferentiableAt ℝ (flatGradient (flattenedScalar i g u)) z) :
    let A (y : P) := flatGraphCoefficient (gradient g y.1) (flatGradient (flattenedScalar i g u) y)
    (fderiv ℝ (flatGradient (flattenedScalar i g u)) z (0,1)).2 =
      (inner ℝ (gradient g z.1) (fderiv ℝ (flatGradient (flattenedScalar i g u)) z (0,1)).1 -
        ∑ j : Fin d, fderiv ℝ (fun y ↦ inner ℝ (A y).1 (EuclideanSpace.basisFun (Fin d) ℝ j))
          z (EuclideanSpace.basisFun (Fin d) ℝ j,0)) / (1+‖gradient g z.1‖^2) := by
  let A (y : P) := flatGraphCoefficient (gradient g y.1) (flatGradient (flattenedScalar i g u) y)
  change _ = (_ - ∑ j : Fin d, _) / _
  have H : productFluxDivergence A z = 0 := (flattened_laplacian_divergence i gs us z).trans h
  unfold productFluxDivergence at H
  conv at H in fderiv ℝ (fun w => (A w).2) z (0,1) =>
    rw [flattened_flux_vertical_derivative ((sourceGradient_contDiff_one gs).differentiable le_rfl _) vd]
  apply (eq_div_iff (show 1+‖gradient g z.1‖^2 ≠ 0 by positivity)).2
  linarith only [H]

#print axioms flattened_flux_vertical_derivative
#print axioms flattened_harmonic_recovers_pure_normal
end
end WassersteinHarmonicMapUniqueness
