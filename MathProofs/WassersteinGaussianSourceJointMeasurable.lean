import MathProofs.WassersteinGaussianWeakIntegratedEntropy
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Joint measurability for the actual variable-time heated density and
its weak derivative with a measurable velocity representative. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ContDiff ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceDensity_and_deriv_measurable {d q : ℕ}
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    (τ : Coord d → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (v : Fin d → Phase d q → Coord q) (i : Fin d) (mv : Measurable (v i)) :
    Measurable (Function.uncurry (gaussianSourceDensity τ κ)) ∧
    Measurable (Function.uncurry (gaussianSourceDensityDeriv τ κ v i)) := by
  let S := (Coord d × Coord q) × Coord q
  let η : Kernel (Coord d × Coord q) (Coord q) := κ.comap Prod.fst measurable_fst
  let t (p : S) := τ p.1.1
  let u (p : S) := v i (p.1.1,p.2)
  let a (p : S) := fderiv ℝ τ p.1.1 (Pi.single i 1)
  let Δ (j : Fin q) (p : S) := p.1.2 j-p.2 j
  have mt : Measurable t := hτ.continuous.measurable.comp (measurable_fst.comp measurable_fst)
  have mu : Measurable u := mv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have ma : Measurable a :=
    (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
      (hτ.continuous_fderiv (by simp))).comp (continuous_fst.comp continuous_fst)).measurable
  have md (j : Fin q) : Measurable (Δ j) :=
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).sub
      ((measurable_pi_apply j).comp measurable_snd)
  let G (p : S) := gaussianRealHeatKernel (t p) p.2 p.1.2
  have mG : Measurable G := by
    unfold G gaussianRealHeatKernel heatNormalizingConstant
    exact (((mt.const_mul (4*Real.pi)).sqrt).inv.pow_const _).mul
      (((Finset.measurable_sum _ fun j _ ↦ (md j).pow_const 2).neg.div (mt.const_mul 4)).exp)
  let H (p : S) := G p*(a p*gaussianKernelTimeFactor (t p) p.2 p.1.2 +
    gaussianKernelLatentFactor (t p) p.2 p.1.2 (u p))
  have mH : Measurable H := by
    unfold H gaussianKernelTimeFactor gaussianKernelLatentFactor
    exact mG.mul ((ma.mul ((measurable_const.div (mt.const_mul 2)).add
      ((Finset.measurable_sum _ fun j _ ↦ (md j).pow_const 2).div ((mt.pow_const 2).const_mul 4)))).add
      ((Finset.measurable_sum _ fun j _ ↦ (md j).mul ((measurable_pi_apply j).comp mu)).div (mt.const_mul 2)))
  have GG : Measurable (fun p : Coord d × Coord q ↦ ∫ y, G (p,y) ∂η p) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=η) (f:=fun p y ↦ G (p,y))
      mG.stronglyMeasurable).measurable
  have HH : Measurable (fun p : Coord d × Coord q ↦ ∫ y, H (p,y) ∂η p) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=η) (f:=fun p y ↦ H (p,y))
      mH.stronglyMeasurable).measurable
  simpa only [η,Kernel.comap_apply,gaussianSourceDensity,gaussianSourceDensityDeriv,G,H,t,a,u,
    Function.uncurry] using And.intro GG HH

theorem gaussianSourceEntropy_weakDerivative {d q : ℕ}
    {Ω U : Set (Coord d)} (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hK : IsCompact (closure U))
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {τ : Coord d → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R)
    (hτa : ∀ x ∈ closure U, a ≤ τ x) (hτb : ∀ x ∈ closure U, τ x ≤ b)
    (hDsq : ∀ y ∈ D, heatNormSq y ≤ R) (i : Fin d) (mv : Measurable (v i)) :
    weakDirectionalDerivative volume U (Pi.single i 1)
      (U.indicator (fun x ↦ ∫ z, let r := gaussianSourceDensity τ κ x z; r*Real.log r))
      (U.indicator (fun x ↦ ∫ z, (1+Real.log (gaussianSourceDensity τ κ x z)) *
        gaussianSourceDensityDeriv τ κ v i x z)) := by
  obtain ⟨M,N⟩ := gaussianSourceDensity_and_deriv_measurable κ τ hτ v i mv
  let ϟ := (volume : Measure (Coord d)).prod (volume : Measure (Coord q))
  have M1 := ((M.mul M.log).indicator (hU.measurableSet.preimage
    (measurable_fst : Measurable (Prod.fst : Coord d × Coord q → Coord d)))).aestronglyMeasurable (μ:=ϟ)
  have M2 := ((((measurable_const : Measurable (fun _ : Coord d × Coord q ↦ (1:ℝ))).add M.log).mul N).indicator (hU.measurableSet.preimage
    (measurable_fst : Measurable (Prod.fst : Coord d × Coord q → Coord d)))).aestronglyMeasurable (μ:=ϟ)
  have L := gaussianSourceEntropy_weakDerivative_of_measurable_pair hΩ hU hUΩ hK
    hv hD hκ hτ ha hab hR hτa hτb hDsq i M1 M2
  intro ψ hψ hc hs
  have I₁ (x : Coord d) : (∫ z, U.indicator
      (fun x ↦ let r := gaussianSourceDensity τ κ x z; r*Real.log r) x) =
      U.indicator (fun x ↦ ∫ z, let r := gaussianSourceDensity τ κ x z; r*Real.log r) x := by
    by_cases h : x ∈ U <;> simp [h]
  have I₂ (x : Coord d) : (∫ z, U.indicator
      (fun x ↦ (1+Real.log (gaussianSourceDensity τ κ x z))*gaussianSourceDensityDeriv τ κ v i x z) x) =
      U.indicator (fun x ↦ ∫ z, (1+Real.log (gaussianSourceDensity τ κ x z))*
        gaussianSourceDensityDeriv τ κ v i x z) x := by
    by_cases h : x ∈ U <;> simp [h]
  have E := L ψ hψ hc hs
  simpa only [I₁,I₂] using E

#print axioms gaussianSourceEntropy_weakDerivative
end
end WassersteinHarmonicMapUniqueness
