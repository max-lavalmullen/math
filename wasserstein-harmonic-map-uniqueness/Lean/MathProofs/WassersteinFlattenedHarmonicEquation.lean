import MathProofs.WassersteinRellichEuclideanSplit
import MathProofs.WassersteinSmoothProjectedGreenFlux
import MathProofs.WassersteinTangentialEnergyAlgebra

/-! Pull back the actual Laplacian through the unit-Jacobian graph shear. The
    coefficient matrix is a square of the inverse derivative; no elliptic
    regularity claim is implicit in this interior identity. -/
open Set Metric Filter InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ

def flatGraphCoefficient (q : X) (w : P) : P :=
  (w.1-w.2 • q, (1+‖q‖^2)*w.2-inner ℝ q w.1)

theorem flatGraphCoefficient_energy (q : X) (w : P) :
    inner ℝ (flatGraphCoefficient q w).1 w.1 + (flatGraphCoefficient q w).2*w.2 =
      ‖w.1-w.2 • q‖^2+w.2^2 := by
  simp only [flatGraphCoefficient,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,real_inner_smul_right]
  rw [real_inner_comm w.1 q]
  ring

def flatGradient (v : P → ℝ) (z : P) : P :=
  (gradient (fun x : X => v (x,z.2)) z.1,
    fderiv ℝ v z (0,1))

def flattenedScalar (i : Fin (d+1)) (g : X → ℝ) (u : E → ℝ) (z : P) : ℝ :=
  u (rellichVerticalSplit i (z.1,z.2+g z.1))

set_option maxHeartbeats 1300000 in
theorem flattened_gradient_flux (i : Fin (d+1)) {g : X → ℝ} {u : E → ℝ} {z : P}
    (gd : DifferentiableAt ℝ g z.1)
    (ud : DifferentiableAt ℝ u (rellichVerticalSplit i (z.1,z.2+g z.1))) :
    flatGraphCoefficient (gradient g z.1) (flatGradient (flattenedScalar i g u) z) =
      graphShearFlux g (fun w ↦ (rellichVerticalSplit i).symm
        (gradient u (rellichVerticalSplit i w))) z := by
  let A := rellichVerticalSplit i
  let w := A.symm (gradient u (A (z.1,z.2+g z.1)))
  let v := flattenedScalar i g u
  have vD (b : P) : fderiv ℝ v z b =
      inner ℝ w.1 b.1+w.2*(b.2+fderiv ℝ g z.1 b.1) := by
    let G (q : P) := (q.1,q.2+g q.1)
    have gd' : DifferentiableAt ℝ G z :=
      differentiableAt_fst.prodMk (differentiableAt_snd.add (gd.comp z differentiableAt_fst))
    change fderiv ℝ ((u ∘ A) ∘ G) z b = _
    rw [fderiv_comp z (ud.comp _ A.differentiableAt) gd',ContinuousLinearMap.comp_apply,
      fderiv_comp (G z) ud A.differentiableAt,ContinuousLinearMap.comp_apply,
      graphShear_derivative_apply gd, A.fderiv,← gradient_inner_eq_fderiv]
    rw [show gradient u (A (z.1,z.2+g z.1)) = A w from (A.apply_symm_apply _).symm]
    exact rellichVerticalSplit_inner i w _
  have vert : (flatGradient v z).2 = w.2 := by
    change fderiv ℝ v z (0,1) = w.2
    rw [vD]
    simp
  have hor : (flatGradient v z).1 = w.1+w.2 • gradient g z.1 := by
    apply ext_inner_right ℝ
    intro ξ
    let J : X → P := fun x => (x,z.2)
    let Q (q : P) := (q.1,q.2+g q.1)
    have gd' : DifferentiableAt ℝ Q z :=
      differentiableAt_fst.prodMk (differentiableAt_snd.add (gd.comp z differentiableAt_fst))
    have vd : DifferentiableAt ℝ v z := ud.comp z (A.differentiableAt.comp z gd')
    change inner ℝ (gradient (v ∘ J) z.1) ξ = _
    rw [gradient_inner_eq_fderiv]
    have jd : HasFDerivAt J
        ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have h := (vd.hasFDerivAt.comp z.1 jd).fderiv
    have hξ := congrArg (fun f : X →L[ℝ] ℝ => f ξ) h
    change fderiv ℝ (v ∘ J) z.1 ξ = fderiv ℝ v z (ξ,0) at hξ
    rw [hξ,vD,inner_add_left,real_inner_smul_left,gradient_inner_eq_fderiv]
    simp
  apply Prod.ext
  · change (flatGradient v z).1-(flatGradient v z).2 • gradient g z.1 = w.1
    rw [vert,hor,add_sub_cancel_right]
  · change (1+‖gradient g z.1‖^2)*(flatGradient v z).2 -
      inner ℝ (gradient g z.1) (flatGradient v z).1 = w.2 - fderiv ℝ g z.1 w.1
    rw [hor,vert,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq, gradient_inner_eq_fderiv]
    ring

set_option maxHeartbeats 1300000 in
theorem flattened_laplacian_divergence (i : Fin (d+1)) {g : X → ℝ} {u : E → ℝ}
    (gs : ContDiff ℝ 2 g) (us : ContDiff ℝ 2 u) (z : P) :
    productFluxDivergence
      (fun y => flatGraphCoefficient (gradient g y.1) (flatGradient (flattenedScalar i g u) y)) z =
      Δ u (rellichVerticalSplit i (z.1,z.2+g z.1)) := by
  let A := rellichVerticalSplit i
  let F (w : P) := A.symm (gradient u (A w))
  have E0 : (fun y => flatGraphCoefficient (gradient g y.1) (flatGradient (flattenedScalar i g u) y)) =
      graphShearFlux g F := by
    funext y
    exact flattened_gradient_flux i (gs.differentiable (by norm_num) y.1)
      (us.differentiable (by norm_num) _)
  have H := sourceGradient_contDiff_one us
  have FF : ContDiff ℝ 1 F := A.symm.contDiff.comp (H.comp A.contDiff)
  rw [E0,graphShearFlux_divergence gs FF,rellichVerticalSplit_divergence_transport i (H.differentiable le_rfl _)]
  exact sourceGradient_traceDivergence us.contDiffAt

#print axioms flatGraphCoefficient_energy
#print axioms flattened_gradient_flux
#print axioms flattened_laplacian_divergence
end
end WassersteinHarmonicMapUniqueness
