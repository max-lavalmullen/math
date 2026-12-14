import MathProofs.SequentialSlopeEntropyDivergenceW33
import MathProofs.SequentialGaussianSlopeShortRect

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1800000

theorem integrate_strip_divergence {K H F D : ℝ → ℝ → ℝ} {c Z : ℝ} (hZ : 0 ≤ Z)
    (hK : Continuous (Function.uncurry K)) (hD : Continuous (Function.uncurry D))
    (hH : ∀ u ∈ Icc (0:ℝ) 1, ∀ z, HasDerivAt (fun t ↦ H t z) (c*K u z-D u z) u)
    (hF : ∀ u z, HasDerivAt (F u) (D u z) z)
    (h₀ : ∀ z, H 0 z = 0) (h₁ : ∀ u, F u 0 = 0) :
    c*(∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..Z, K u z) =
      (∫ z in (0:ℝ)..Z, H 1 z)+(∫ u in (0:ℝ)..1, F u Z) := by
  let G := fun u z ↦ c*K u z-D u z
  have hG : Continuous (Function.uncurry G) := (continuous_const.mul hK).sub hD
  have hSwap : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..Z, G u z) =
      ∫ z in (0:ℝ)..Z, ∫ u in (0:ℝ)..1, G u z := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hZ]
    apply integral_integral_swap
    rw [Measure.prod_restrict]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hTI (z : ℝ) : (∫ u in (0:ℝ)..1, G u z) = H 1 z := by
    have hc : Continuous (fun u ↦ G u z) := hG.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ H t z)
      (fun u hu ↦ by
        rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hu
        exact hH u hu z)
      (hc.intervalIntegrable 0 1),h₀,sub_zero]
  have hOI (u : ℝ) : (∫ z in (0:ℝ)..Z, D u z) = F u Z := by
    have hc : Continuous (D u) := hD.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hF u z) (hc.intervalIntegrable 0 Z),h₁,sub_zero]
  simp_rw [hTI] at hSwap
  have hGI (u : ℝ) : (∫ z in (0:ℝ)..Z, G u z) =
      c*(∫ z in (0:ℝ)..Z, K u z) - ∫ z in (0:ℝ)..Z, D u z := by
    have hKc : Continuous (K u) := hK.comp (continuous_const.prodMk continuous_id)
    have hDc : Continuous (D u) := hD.comp (continuous_const.prodMk continuous_id)
    dsimp only [G]
    rw [intervalIntegral.integral_sub ((hKc.intervalIntegrable 0 Z).const_mul _)
      (hDc.intervalIntegrable 0 Z),intervalIntegral.integral_const_mul]
  simp_rw [hGI] at hSwap
  have hkI := intervalIntegrable_iterated_of_continuous (f := Function.uncurry K)
    (a := 0) (b := 1) (c := 0) (d := Z) zero_le_one hZ hK
  have hdI := intervalIntegrable_iterated_of_continuous (f := Function.uncurry D)
    (a := 0) (b := 1) (c := 0) (d := Z) zero_le_one hZ hD
  simp only [Function.uncurry] at hkI hdI
  rw [intervalIntegral.integral_sub (hkI.const_mul _) hdI,intervalIntegral.integral_const_mul] at hSwap
  simp_rw [hOI] at hSwap
  linarith only [hSwap]

private theorem slopeEntropyFlux_z_continuous {b w : ℝ} (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ slopeEntropyFlux_z b w p.1 p.2) := by
  let L := fun p : ℝ × ℝ ↦ gapLikelihood b p.1 p.2
  let S := fun p : ℝ × ℝ ↦ gapLikelihoodOdd b p.1 p.2
  let M := fun p : ℝ × ℝ ↦ gapMix w (L p)
  have hL : Continuous L := by unfold L gapLikelihood; fun_prop
  have hS : Continuous S := by unfold S gapLikelihoodOdd; fun_prop
  have hM : Continuous M := by unfold M gapMix; exact continuous_const.add (continuous_const.mul hL)
  have hL₀ (p : ℝ × ℝ) : L p ≠ 0 := (gapLikelihood_pos b p.1 p.2).ne'
  have hM₀ (p : ℝ × ℝ) : M p ≠ 0 := (gapMix_pos hw (gapLikelihood_pos b p.1 p.2)).ne'
  have h : Continuous (fun p ↦ slopeEntropyLog w (L p)) :=
    (hL.log hL₀).sub (hM.log hM₀)
  have hd : Continuous (fun p ↦ slopeEntropyLogD w (L p)) :=
    (continuous_const.div hL hL₀).sub (continuous_const.div hM hM₀)
  have hdd : Continuous (fun p ↦ (-1:ℝ)/(L p)^2+w^2/(M p)^2) :=
    (continuous_const.div (hL.pow 2) (fun p ↦ pow_ne_zero _ (hL₀ p))).add
      (continuous_const.div (hM.pow 2) (fun p ↦ pow_ne_zero _ (hM₀ p)))
  have hp : Continuous phi := continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_phi z).continuousAt
  let A := fun p : ℝ × ℝ ↦ p.1*(p.2*S p-b*p.1*L p)
  let T := fun p : ℝ × ℝ ↦ S p+b*p.1*(p.2*L p-b*p.1*S p)
  let SL := fun p : ℝ × ℝ ↦ b*p.1*S p
  let SS := fun p : ℝ × ℝ ↦ b*p.1*L p
  have ha : Continuous A := by unfold A; fun_prop
  have ht : Continuous T := by unfold T; fun_prop
  have hsl : Continuous SL := by unfold SL; fun_prop
  have hss : Continuous SS := by unfold SS; fun_prop
  show Continuous (fun p : ℝ × ℝ ↦ b*phi p.2*
    (-p.2*(T p*(1+slopeEntropyLog w (L p))+b*S p*A p*slopeEntropyLogD w (L p)-
      2*S p*slopeEntropyLog w (L p)) +
      (SS p+b*p.1*(L p+p.2*SL p-b*p.1*SS p))*(1+slopeEntropyLog w (L p))+
      T p*slopeEntropyLogD w (L p)*SL p+
      b*(SS p*A p*slopeEntropyLogD w (L p)+S p*(p.1*T p)*slopeEntropyLogD w (L p)+
        S p*A p*((-1:ℝ)/(L p)^2+w^2/(M p)^2)*SL p)-
      2*(SS p*slopeEntropyLog w (L p)+S p*slopeEntropyLogD w (L p)*SL p)))
  fun_prop

theorem slopeEntropy_strip_identity {b w Z : ℝ} (hw : w ∈ Ioo 0 1) (hZ : 0 ≤ Z) :
    b^3 * (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..Z, realAppendixKernel 1 b b w u z) =
      (∫ z in (0:ℝ)..Z, slopeEntropyDensity b w 1 z) +
        (∫ u in (0:ℝ)..1, slopeEntropyFlux b w u Z) := by
  apply integrate_strip_divergence (D := slopeEntropyFlux_z b w) hZ
    (shortSlopeKernel_continuous b w hw) (slopeEntropyFlux_z_continuous hw)
  · intro u hu z
    have h := slopeEntropy_divergence (b := b) (z := z) hu.1 hw
    have e : b^3*realAppendixKernel 1 b b w u z-slopeEntropyFlux_z b w u z =
      slopeEntropyDensity_t b w u z := by linarith only [h]
    rw [e]
    exact slopeEntropyDensity_time_hasDerivAt hw
  · intro u z
    exact slopeEntropyFlux_obs_hasDerivAt hw
  · intro z
    have e : gapMix w 1 = 1 := by unfold gapMix; ring
    simp [slopeEntropyDensity,slopeLikeA,slopeCorrEntropy,gapLikelihood,e]
  · intro u
    simp [slopeEntropyFlux,slopeEntropyFluxInner,slopeLikeT,slopeLikeA,gapLikelihoodOdd]

#print axioms slopeEntropy_strip_identity
end
end MathProofs.SequentialRobustLearning
