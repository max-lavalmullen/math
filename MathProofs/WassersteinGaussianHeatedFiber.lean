import MathProofs.WassersteinGaussianHeatedVelocity
import MathProofs.WassersteinGaussianConditionalPairing
import MathProofs.WassersteinGaussianTiltedBounds

/-! Fiberwise identification of the explicit observed velocity as the
conditional latent affine velocity, including the zero-amplitude branch. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem latentHeatKernel_eq_actualHeatLaw {d q : ℕ} {b : Coord d → ℝ}
    (hb : Measurable b) (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    (x : Coord d) (hx : 0 < b x) :
    let s := amplitudeHeatTime (b x)
    let hs : s ≠ 0 := by
      intro e
      exact (sq_pos_of_ne_zero hx.ne').ne' (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) e)
    latentHeatKernel b κ (heatNoise q 1) x = actualHeatLaw hs (κ x) := by
  intro s hs
  let T (p : HeatCoord q × HeatCoord q) := (p.1,p.1+b x • p.2)
  have mt : Measurable T := measurable_fst.prodMk (measurable_fst.add (measurable_const.smul measurable_snd))
  have pair := gaussian_joint_amplitude (κ x) hx
  change gaussianObsJoint hs (κ x) = ((κ x).prod (heatNoise q 1)).map T at pair
  letI := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  rw [latentHeatKernel_apply hb,actualHeatLaw,pair,Measure.map_map measurable_snd mt]
  rfl

theorem gaussianHeatedVelocity_fiber_pairing {d q : ℕ} {b : Coord d → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} (i : Fin d) (j : Fin q) (x : Coord d)
    (mv : Measurable (fun y ↦ v i (x,y) j)) (iv : MemLp (fun y ↦ v i (x,y) j) 2 (κ x))
    (ij : MemLp (fun y : Coord q ↦ y j) 2 (κ x))
    {g : Coord q → ℝ} (mg : Measurable g)
    (ig : MemLp g 2 (latentHeatKernel b κ (heatNoise q 1) x)) :
    (∫ z, gaussianHeatedVelocity b κ v i (x,z) j*g z ∂latentHeatKernel b κ (heatNoise q 1) x) =
      ∫ p : Coord q × Coord q,
        (v i (x,p.1) j+(fderiv ℝ b x (Pi.single i 1))*p.2 j)*g (p.1+b x • p.2)
        ∂((κ x).prod (heatNoise q 1)) := by
  have hbM := hb.continuous.measurable
  letI := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  by_cases hx : 0 < b x
  · let s := amplitudeHeatTime (b x)
    have hs : s ≠ 0 := by
      intro e
      exact (sq_pos_of_ne_zero hx.ne').ne' (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) e)
    let a := fderiv ℝ (fun z ↦ (b z)^2) x (Pi.single i 1)
    let T (p : Coord q × Coord q) := (p.1,p.1+b x • p.2)
    let F (p : Coord q × Coord q) := (v i (x,p.1) j-a*gaussianNoiseScore (s:=s) j p)*g p.2
    have eta : latentHeatKernel b κ (heatNoise q 1) x = actualHeatLaw hs (κ x) :=
      latentHeatKernel_eq_actualHeatLaw hbM κ x hx
    have mT : Measurable T :=
      measurable_fst.prodMk (measurable_fst.add (measurable_const.smul measurable_snd))
    have mF : Measurable F := ((mv.comp measurable_fst).sub (measurable_const.mul
      (measurable_const.mul (((measurable_pi_apply j).comp measurable_fst).sub
        ((measurable_pi_apply j).comp measurable_snd))))).mul (mg.comp measurable_snd)
    rw [eta] at ig ⊢
    have hCW (z : Coord q) : gaussianHeatedVelocity b κ v i (x,z) j =
        observationPredictor (gaussianHeatObservation s hs) (κ x) (fun y ↦ v i (x,y) j) z -
          a*gaussianObservedScore hs (κ x) j z :=
      gaussianHeatedVelocity_positive κ v i x z hx j
    simp_rw [hCW]
    have H := gaussian_affine_conditional_pairing hs (κ x) mv iv mg ig j ij a
    change _ = ∫ p, F p ∂gaussianObsJoint hs (κ x) at H
    have P : gaussianObsJoint hs (κ x) = ((κ x).prod (heatNoise q 1)).map T :=
      gaussian_joint_amplitude (κ x) hx
    rw [P,integral_map mT.aemeasurable mF.aestronglyMeasurable] at H
    refine H.trans (integral_congr_ae (Eventually.of_forall fun p ↦ ?_))
    have drift := latentHeatDrift_positive (hb.differentiable (by simp)) x
      (Pi.single i 1) p.2 j hx.ne'
    change (v i (x,p.1) j-a*gaussianNoiseScore (s:=s) j (T p))*g (p.1+b x • p.2) = _
    congr 1
    rw [drift]
    change v i (x,p.1) j - a*((2*(b x)^2)⁻¹*(p.1 j-(p.1+b x • p.2) j)) =
      v i (x,p.1) j+a*(b x*p.2 j)/(2*(b x)^2)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · have hbz : b x = 0 := le_antisymm (not_lt.mp hx) (hb0 x)
    have dbz := latentHeatDrift_zero hb0 hbz
    simp only [latentHeatKernel_apply_zero hbM κ (heatNoise q 1) x hbz,
      gaussianHeatedVelocity_zero κ v i x _ hbz,dbz,ContinuousLinearMap.zero_apply,
      zero_mul,add_zero,hbz,zero_smul]
    have me : Measurable (fun y : Coord q ↦ v i (x,y) j*g y) := mv.mul mg
    have H := integral_map (μ:=(κ x).prod (heatNoise q 1)) measurable_fst.aemeasurable me.aestronglyMeasurable
    rw [Measure.map_fst_prod, measure_univ,one_smul] at H
    exact H

#print axioms latentHeatKernel_eq_actualHeatLaw
#print axioms gaussianHeatedVelocity_fiber_pairing
end
end WassersteinHarmonicMapUniqueness
