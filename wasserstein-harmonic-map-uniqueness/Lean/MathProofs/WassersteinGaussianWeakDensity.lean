import MathProofs.WassersteinPhaseSliceIntegrability
import MathProofs.WassersteinPhaseFiberIntegrability

/-! The positive-time Gaussian mixture density has its actual weak
source derivative on each compact source slice. The original law can
be singular. The compact support and L² velocity discharge the local
integrability conditions, rather than assuming differentiability in x. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ContDiff ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianSourceDensity {d q : ℕ} (τ : Coord d → ℝ) (κ : Kernel (Coord d) (Coord q))
    (x : Coord d) (z : Coord q) : ℝ := ∫ y, gaussianRealHeatKernel (τ x) y z ∂κ x

def gaussianSourceDensityDeriv {d q : ℕ} (τ : Coord d → ℝ) (κ : Kernel (Coord d) (Coord q))
    (v : Fin d → Phase d q → Coord q) (i : Fin d) (x : Coord d) (z : Coord q) : ℝ :=
  ∫ y, gaussianRealHeatKernel (τ x) y z *
    ((fderiv ℝ τ x (Pi.single i 1))*gaussianKernelTimeFactor (τ x) y z +
      gaussianKernelLatentFactor (τ x) y z (v i (x,y))) ∂κ x

theorem gaussianSourceDensity_weakDerivative {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : MeasurableSet Ω) (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    (hK : IsCompact (closure U))
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {τ : Coord d → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτp : ∀ x ∈ closure U, 0 < τ x)
    (i : Fin d) (z : Coord q) (a₀ : ℝ) :
    Integrable (U.indicator (fun x ↦ gaussianSourceDensity τ κ x z)) volume ∧
    Integrable (U.indicator (fun x ↦ gaussianSourceDensityDeriv τ κ v i x z)) volume ∧
    weakDirectionalDerivative volume U (Pi.single i 1)
      (fun x ↦ U.indicator (fun x ↦ gaussianSourceDensity τ κ x z) x + Uᶜ.indicator (fun _ ↦ a₀) x)
      (fun x ↦ U.indicator (fun x ↦ gaussianSourceDensityDeriv τ κ v i x z) x) := by
  let e : Coord d := Pi.single i 1
  let ν := phaseMeasure Ω κ
  let A (p : Phase d q) := gaussianRealHeatKernel (τ p.1) p.2 z
  let C (p : Phase d q) := A p * (fderiv ℝ τ p.1 e) * gaussianKernelTimeFactor (τ p.1) p.2 z
  let E (j : Fin q) (p : Phase d q) := A p*(z j-p.2 j)/(2*τ p.1)
  let B (p : Phase d q) := A p * ((fderiv ℝ τ p.1 e)*gaussianKernelTimeFactor (τ p.1) p.2 z +
      gaussianKernelLatentFactor (τ p.1) p.2 z (v i p))
  let S : Set (Phase d q) := closure U ×ˢ D
  have h0 (p : Phase d q) (hp : p ∈ S) : 0 < τ p.1 := hτp p.1 hp.1
  have cT : Continuous (fun p : Phase d q ↦ τ p.1) := hτ.continuous.comp continuous_fst
  have cTd : Continuous (fun p : Phase d q ↦ fderiv ℝ τ p.1 e) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hτ.continuous_fderiv (by simp))).comp continuous_fst
  have mA : Measurable A := gaussian_real_heat_measurable_on_phase hτ.continuous.measurable z
  have cA : ContinuousOn A S := gaussian_real_heat_continuous_on_phase hτ.continuous z h0
  have dy (j : Fin q) : Continuous (fun p : Phase d q ↦ z j-p.2 j) :=
    continuous_const.sub ((continuous_apply j).comp continuous_snd)
  have cS : Continuous (fun p : Phase d q ↦ ∑ j,(z j-p.2 j)^2) :=
    continuous_finset_sum _ fun j _ ↦ (dy j).pow 2
  have c2 : Continuous (fun p : Phase d q ↦ 2*τ p.1) := continuous_const.mul cT
  have c4 : Continuous (fun p : Phase d q ↦ 4*(τ p.1)^2) := continuous_const.mul (cT.pow 2)
  have n2 (p : Phase d q) (hp : p ∈ S) : 2*τ p.1 ≠ 0 := mul_ne_zero (by norm_num) (h0 p hp).ne'
  have n4 (p : Phase d q) (hp : p ∈ S) : 4*(τ p.1)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (h0 p hp).ne')
  have mC : Measurable C := (mA.mul cTd.measurable).mul
    ((measurable_const.div c2.measurable).add (cS.measurable.div c4.measurable))
  have cC : ContinuousOn C S := (cA.mul cTd.continuousOn).mul
    ((continuousOn_const.div c2.continuousOn n2).add (cS.continuousOn.div c4.continuousOn n4))
  have mE (j : Fin q) : Measurable (E j) := (mA.mul (dy j).measurable).div c2.measurable
  have cE (j : Fin q) : ContinuousOn (E j) S := (cA.mul (dy j).continuousOn).div c2.continuousOn n2
  have I₁ : Integrable (fun p ↦ U.indicator (fun _ ↦ A p) p.1) ν := by
    simpa only [mul_one] using phase_slice_bounded_mul_integrable hU hD hK hκ mA cA
      (integrable_const (μ:=ν) (1:ℝ))
  have IC : Integrable (fun p ↦ U.indicator (fun _ ↦ C p) p.1) ν := by
    simpa only [mul_one] using phase_slice_bounded_mul_integrable hU hD hK hκ mC cC
      (integrable_const (μ:=ν) (1:ℝ))
  have IE (j : Fin q) : Integrable (fun p ↦ U.indicator (fun _ ↦ E j p*v i p j) p.1) ν :=
    phase_slice_bounded_mul_integrable hU hD hK hκ (mE j) (cE j)
      ((admissible_coordinate_memLp hv i j).integrable (by norm_num))
  have I₂ : Integrable (fun p ↦ U.indicator (fun _ ↦ B p) p.1) ν := by
    refine (IC.add (integrable_finset_sum (Finset.univ : Finset (Fin q)) (fun j _ ↦ IE j))).congr (Eventually.of_forall fun p ↦ ?_)
    change U.indicator (fun _ ↦ C p) p.1 +
      ∑ j, U.indicator (fun _ ↦ E j p*v i p j) p.1 = U.indicator (fun _ ↦ B p) p.1
    by_cases hp : p.1 ∈ U
    · simp only [indicator_of_mem hp]
      have EE : (∑ j, E j p * v i p j) =
          A p * ((∑ j,(z j-p.2 j)*v i p j)/(2*τ p.1)) := by
        rw [Finset.sum_div,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [E]
        ring
      rw [EE]
      dsimp [B,C,gaussianKernelLatentFactor]
      ring
    · simp [hp]
  refine ⟨indicator_integral_fiber_integrable hΩ hUΩ I₁,indicator_integral_fiber_integrable hΩ hUΩ I₂,?_⟩
  obtain ⟨η,hη,hηC,hη1⟩ := compact_target_cutoff_one hD
  apply phase_weak_disintegrate hΩ hU hUΩ A B e I₁ I₂ _ a₀
  intro ψ hψ hψC hψS
  have H := gaussianPhaseProbe_weak hv hD.measurableSet hκ hτ hψ hψC (hψS.trans hUΩ)
    (fun x hx ↦ hτp x (subset_closure (hψS hx))) hη hηC hη1 i z
  convert H using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun p ↦ by dsimp [A,B,e]; ring

#print axioms gaussianSourceDensity_weakDerivative
end
end WassersteinHarmonicMapUniqueness
