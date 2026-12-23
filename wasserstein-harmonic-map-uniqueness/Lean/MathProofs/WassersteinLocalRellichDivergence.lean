import MathProofs.WassersteinLocalGraphPiola
import MathProofs.WassersteinFlattenedWeakCore
import MathProofs.WassersteinSmoothProjectedGreenFlux

/-! Interior divergence identities for the exact Green and Rellich
fields; only their local derivatives are required. -/
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "E" => SourceEuclidean (d+1)

theorem flatPhysicalFlux_divergence_at (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ 2 g) {F : E → E} (z : P)
    (fd : DifferentiableAt ℝ F (flatChart i g gs.continuous z)) :
    productFluxDivergence (flatPhysicalFlux i g F) z =
      sourceTraceDivergence F (flatChart i g gs.continuous z) := by
  let A := rellichVerticalSplit i
  let v : P → P := A.symm ∘ F ∘ A
  let s : P := (z.1,z.2+g z.1)
  have ds : DifferentiableAt ℝ v s := A.symm.differentiableAt.comp s (fd.comp s A.differentiableAt)
  change productFluxDivergence (graphShearFlux g v) z = sourceTraceDivergence F (A s)
  rw [graphShearFlux_divergence_at gs z ds]
  exact rellichVerticalSplit_divergence_transport i fd

theorem gradient_contDiffAt_one_of_two {u : E → ℝ} {x : E}
    (us : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (gradient u) x :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (us.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2))

theorem rellich_field_contDiffAt_one {u : E → ℝ} {x : E}
    (us : ContDiffAt ℝ 2 u x) (b : E) : ContDiffAt ℝ 1 (sourceRellichField u b) x := by
  have q := gradient_contDiffAt_one_of_two us
  rw [show sourceRellichField u b = (fun x =>
    inner ℝ (gradient u x) (gradient u x) • b - (2*inner ℝ (gradient u x) b) • gradient u x) by
      funext y; rw [sourceRellichField,real_inner_self_eq_norm_sq]]
  exact ((q.inner ℝ q).smul contDiffAt_const).sub
    ((contDiffAt_const.mul (q.inner ℝ contDiffAt_const)).smul q)

theorem localized_rellich_field_divergence {u χ : E → ℝ} {x : E}
    (us : ContDiffAt ℝ 2 u x) (cs : DifferentiableAt ℝ χ x) (b : E) :
    sourceTraceDivergence (fun y => χ y • sourceRellichField u b y) x =
      fderiv ℝ χ x (sourceRellichField u b x) -
        2*χ x*inner ℝ (gradient u x) b*Δ u x := by
  rw [sourceTraceDivergence_smul cs ((rellich_field_contDiffAt_one us b).differentiableAt le_rfl),
      sourceRellichField_divergence us b]
  ring

theorem localized_green_field_divergence {u f : E → ℝ} {x : E}
    (us : ContDiffAt ℝ 2 u x) (fs : ContDiffAt ℝ 2 f x) :
    sourceTraceDivergence (fun y => u y • gradient f y - f y • gradient u y) x =
      u x*Δ f x-f x*Δ u x := by
  have du := us.differentiableAt (by norm_num)
  have df := fs.differentiableAt (by norm_num)
  have gu := (gradient_contDiffAt_one_of_two us).differentiableAt le_rfl
  have gf := (gradient_contDiffAt_one_of_two fs).differentiableAt le_rfl
  have F : DifferentiableAt ℝ (fun y => u y • gradient f y) x := du.smul gf
  have G : DifferentiableAt ℝ (fun y => f y • gradient u y) x := df.smul gu
  rw [sourceTraceDivergence_sub F G,
    sourceTraceDivergence_smul du gf,sourceTraceDivergence_smul df gu,
    sourceGradient_traceDivergence us,sourceGradient_traceDivergence fs,
    ← gradient_inner_eq_fderiv,← gradient_inner_eq_fderiv,real_inner_comm (gradient f x)]
  ring

#print axioms flatPhysicalFlux_divergence_at
#print axioms localized_rellich_field_divergence
#print axioms localized_green_field_divergence
end
end WassersteinHarmonicMapUniqueness
