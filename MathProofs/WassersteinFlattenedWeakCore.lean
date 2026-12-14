import MathProofs.WassersteinFlattenedHarmonicEquation

/-! Weak graph-shear change of variables through the actual Dirichlet test
graph. The result applies to L² vector fields, without differentiating them. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ
local notation "ν" => (volume : Measure P)
local notation "ℒ" => (volume : Measure E)

def flatChart (i : Fin (d+1)) (g : X → ℝ) (gc : Continuous g) : P ≃ₜ E :=
  (smoothGraphShear g gc).trans (rellichVerticalSplit i).toHomeomorph

theorem flatChart_preserving (i : Fin (d+1)) (g : X → ℝ) (gc : Continuous g) :
    MeasurePreserving (flatChart i g gc) ν ℒ := by
  exact (rellichVerticalSplit_preserving i).comp (graphShear_measurePreserving volume gc.measurable)

def flatPair (v w : P) : ℝ := inner ℝ v.1 w.1 + v.2*w.2

def flatPhysicalFlux (i : Fin (d+1)) (g : X → ℝ) (v : E → E) : P → P :=
  graphShearFlux g (fun y => (rellichVerticalSplit i).symm (v (rellichVerticalSplit i y)))

theorem flat_physical_point_pair (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {ψ : P → ℝ} (ψs : ContDiff ℝ ∞ ψ) (v : E → E) (y : P) :
    flatPair (flatPhysicalFlux i g v y) (flatGradient ψ y) =
      inner ℝ (v (flatChart i g gs.continuous y))
        (gradient (ψ ∘ (flatChart i g gs.continuous).symm) (flatChart i g gs.continuous y)) := by
  let T := flatChart i g gs.continuous
  let x := T y
  let A := rellichVerticalSplit i
  let w := A.symm (v x)
  have TD : HasFDerivAt (fun z : P => (z.1,z.2+g z.1))
      ((ContinuousLinearMap.fst ℝ X ℝ).prod
        (ContinuousLinearMap.snd ℝ X ℝ + (fderiv ℝ g y.1).comp (ContinuousLinearMap.fst ℝ X ℝ))) y :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
      ((gs.differentiable (by simp) y.1).hasFDerivAt.comp y hasFDerivAt_fst))
  have TiS : ContDiff ℝ ∞ (T.symm : E → P) := by
    change ContDiff ℝ ∞ ((fun z : P => (z.1,z.2-g z.1)) ∘ A.symm)
    exact (contDiff_fst.prodMk (contDiff_snd.sub (gs.comp contDiff_fst))).comp A.symm.contDiff
  have hp := (ψs.comp TiS).differentiable (by simp) x
  have I : (ψ ∘ T.symm) ∘ T = ψ := by
    funext z
    exact congrArg ψ (T.symm_apply_apply z)
  have calcD := (hp.hasFDerivAt.comp y (A.hasFDerivAt.comp y TD)).fderiv
  rw [show (A ∘ (fun z : P => (z.1,z.2+g z.1))) = (T : P → E) by rfl,I] at calcD
  let e : ℝ := w.2 - fderiv ℝ g y.1 w.1
  have Ju := congrArg (fun D : P →L[ℝ] ℝ => D (w.1,e)) calcD
  change fderiv ℝ ψ y (w.1,e) =
    fderiv ℝ (ψ ∘ T.symm) x (A (w.1, e+ fderiv ℝ g y.1 w.1)) at Ju
  rw [show e + fderiv ℝ g y.1 w.1 = w.2 by dsimp [e]; ring,
    show (w.1,w.2) = w from rfl,A.apply_symm_apply] at Ju
  have Jx : inner ℝ (gradient (fun z : X => ψ (z,y.2)) y.1) w.1 =
      fderiv ℝ ψ y (w.1,0) := by
    rw [gradient_inner_eq_fderiv]
    exact congrArg (fun D : X →L[ℝ] ℝ => D w.1)
      (((ψs.differentiable (by simp) y).hasFDerivAt.comp y.1
         ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1))).fderiv)
  have Jsplit : fderiv ℝ ψ y (w.1,e) =
      fderiv ℝ ψ y (w.1,0) + e * fderiv ℝ ψ y (0,1) := by
    rw [show (w.1,e) = ((w.1,0) : P) + e • ((0,1) : P) by ext <;> simp,
      map_add,map_smul]
    rfl
  change inner ℝ w.1 (gradient (fun z : X => ψ (z,y.2)) y.1) +
      e * fderiv ℝ ψ y (0,1) = inner ℝ (v x) (gradient (ψ ∘ T.symm) x)
  rw [real_inner_comm (gradient (fun z : X => ψ (z,y.2)) y.1) w.1, Jx, ← Jsplit, Ju,
    ← gradient_inner_eq_fderiv, real_inner_comm]

theorem flatChart_inverse_smooth (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ ((flatChart i g gs.continuous).symm : E → P) := by
  change ContDiff ℝ ∞ ((fun z : P => (z.1,z.2-g z.1)) ∘ (rellichVerticalSplit i).symm)
  exact (contDiff_fst.prodMk (contDiff_snd.sub (gs.comp contDiff_fst))).comp
    (rellichVerticalSplit i).symm.contDiff

theorem flat_physical_pair_integral (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {ψ : P → ℝ} (ψs : ContDiff ℝ ∞ ψ) (v : E → E) :
    ∫ y : P, flatPair (flatPhysicalFlux i g v y) (flatGradient ψ y) ∂ν =
      ∫ x : E, inner ℝ (v x) (gradient (ψ ∘ (flatChart i g gs.continuous).symm) x) ∂ℒ := by
  let T := flatChart i g gs.continuous
  let F (x : E) : ℝ := inner ℝ (v x) (gradient (ψ ∘ T.symm) x)
  calc
    _ = ∫ y : P, F (T y) ∂ν := integral_congr_ae
      (Eventually.of_forall fun y => flat_physical_point_pair i gs ψs v y)
    _ = _ := (flatChart_preserving i g gs.continuous).integral_comp
      T.toMeasurableEquiv.measurableEmbedding F

#print axioms flat_physical_pair_integral
end
end WassersteinHarmonicMapUniqueness
