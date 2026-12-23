import MathProofs.SequentialGapEntropyFluxW33
import MathProofs.SequentialGaussianGapShortTransfer

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1700000

private theorem gapFluxZ_continuous {b w : ℝ} (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ gapFluxZ b w p.1 p.2) := by
  let L := fun p : ℝ × ℝ ↦ gapLikelihood b p.1 p.2
  let S := fun p : ℝ × ℝ ↦ gapLikelihoodOdd b p.1 p.2
  let M := fun p : ℝ × ℝ ↦ gapMix w (L p)
  have hL : Continuous L := by unfold L gapLikelihood; fun_prop
  have hS : Continuous S := by unfold S gapLikelihoodOdd; fun_prop
  have hM : Continuous M := by
    unfold M gapMix
    exact continuous_const.add (continuous_const.mul hL)
  have hL₀ (p : ℝ × ℝ) : L p ≠ 0 := (gapLikelihood_pos b p.1 p.2).ne'
  have hM₀ (p : ℝ × ℝ) : M p ≠ 0 := (gapMix_pos hw (gapLikelihood_pos b p.1 p.2)).ne'
  have hD : Continuous (fun p ↦ gapEntropyD w (L p)) := by
    unfold gapEntropyD
    change Continuous (fun p ↦ Real.log (L p)+1-Real.log (M p)+(1-L p)*w/(M p))
    exact (((hL.log hL₀).add continuous_const).sub (hM.log hM₀)).add
      (((continuous_const.sub hL).mul continuous_const).div hM hM₀)
  have hDD : Continuous (fun p ↦ gapEntropyDD w (L p)) := by
    unfold gapEntropyDD
    change Continuous (fun p ↦ ((1-w)^2/(L p)-w^2)/(M p)^2)
    exact (((continuous_const.div hL hL₀).sub continuous_const).div (hM.pow 2)
      (fun p ↦ pow_ne_zero _ (hM₀ p)))
  have hp : Continuous (fun z ↦ phi z) := continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_phi z).continuousAt
  show Continuous (fun p : ℝ × ℝ ↦
    (-p.2*phi p.2)*gapEntropyD w (L p)*S p +
    phi p.2*gapEntropyDD w (L p)*(b*p.1)*(S p)^2 +
    phi p.2*gapEntropyD w (L p)*(b*p.1)*L p)
  fun_prop

private theorem strip_swap {Z : ℝ} (hZ : 0 ≤ Z) {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..Z, F u z) =
      ∫ z in (0:ℝ)..Z, ∫ u in (0:ℝ)..1, F u z := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hZ]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem gapEntropy_strip_identity {b w Z : ℝ} (hw : w ∈ Ioo 0 1) (hZ : 0 ≤ Z) :
    b^2 * (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..Z, gapWeightKernel b w u z) =
      (∫ z in (0:ℝ)..Z, gapEntropyDensity b w 1 z) +
        b*(∫ u in (0:ℝ)..1, gapEntropyFlux b w u Z) := by
  let F := fun u z ↦ b^2*gapWeightKernel b w u z-b*gapFluxZ b w u z
  have hK : Continuous (fun p : ℝ × ℝ ↦ gapWeightKernel b w p.1 p.2) :=
    shortGapKernel_continuous b w hw
  have hG := gapFluxZ_continuous (b := b) hw
  have hF : Continuous (Function.uncurry F) :=
    (continuous_const.mul hK).sub (continuous_const.mul hG)
  have hT (z : ℝ) :
      (∫ u in (0:ℝ)..1, F u z) = gapEntropyDensity b w 1 z := by
    have hFc : Continuous (fun u ↦ F u z) := hF.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ gapEntropyDensity b w t z)
      (fun u hu ↦ by
        rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hu
        exact gapEntropyDensity_time_deriv hu.1 hw)
      (hFc.intervalIntegrable 0 1)]
    simp [gapEntropyDensity,gapEntropy,gapLikelihood]
  have hO (u : ℝ) : (∫ z in (0:ℝ)..Z, gapFluxZ b w u z) = gapEntropyFlux b w u Z := by
    have hGc : Continuous (gapFluxZ b w u) := hG.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ _ ↦ gapEntropyFlux_obs_deriv hw) (hGc.intervalIntegrable 0 Z)]
    simp [gapEntropyFlux,gapLikelihoodOdd]
  have hs := strip_swap hZ hF
  simp_rw [hT] at hs
  have hFcut (u : ℝ) : (∫ z in (0:ℝ)..Z, F u z) =
      b^2*(∫ z in (0:ℝ)..Z, gapWeightKernel b w u z) -
        b*(∫ z in (0:ℝ)..Z, gapFluxZ b w u z) := by
    have hKc : Continuous (gapWeightKernel b w u) := hK.comp (continuous_const.prodMk continuous_id)
    have hGc : Continuous (gapFluxZ b w u) := hG.comp (continuous_const.prodMk continuous_id)
    dsimp only [F]
    rw [intervalIntegral.integral_sub ((hKc.intervalIntegrable 0 Z).const_mul _)
      ((hGc.intervalIntegrable 0 Z).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp_rw [hFcut] at hs
  have hkI := intervalIntegrable_iterated_of_continuous (f := fun p : ℝ × ℝ ↦ gapWeightKernel b w p.1 p.2)
    (a := 0) (b := 1) (c := 0) (d := Z) zero_le_one hZ hK
  have hgI := intervalIntegrable_iterated_of_continuous (f := fun p : ℝ × ℝ ↦ gapFluxZ b w p.1 p.2)
    (a := 0) (b := 1) (c := 0) (d := Z) zero_le_one hZ hG
  rw [intervalIntegral.integral_sub (hkI.const_mul _) (hgI.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hs
  simp_rw [hO] at hs
  linarith only [hs]

#print axioms gapEntropy_strip_identity
end
end MathProofs.SequentialRobustLearning
