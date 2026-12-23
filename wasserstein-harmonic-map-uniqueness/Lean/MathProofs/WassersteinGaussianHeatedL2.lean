import MathProofs.WassersteinGaussianHeatedFiber
import MathProofs.WassersteinSmoothCutoffControl
import MathProofs.WassersteinPhaseFiberIntegrability
import MathProofs.WassersteinGaussianFisherCompact

/-! The actual observed tilted velocity is L² on the whole heated
phase. The positive-time fiber estimate and the zero branch are both
used; no singular density is introduced at b=0. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianHeatedVelocity_fiber_L2 {d q : ℕ} {b : Coord d → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} (i : Fin d) (j : Fin q) (x : Coord d)
    (mv : Measurable (fun y ↦ v i (x,y) j)) (iv : MemLp (fun y ↦ v i (x,y) j) 2 (κ x))
    (ij : MemLp (fun y : Coord q ↦ y j) 2 (κ x)) :
    let η := latentHeatKernel b κ (heatNoise q 1) x
    let W (z : Coord q) := gaussianHeatedVelocity b κ v i (x,z) j
    MemLp W 2 η ∧ (∫ z, W z^2 ∂η) ≤
      2*(∫ y, (v i (x,y) j)^2 ∂κ x)+4*(sourceDirectional (Pi.single i 1) b x)^2 := by
  intro η W
  letI := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  by_cases hx : 0 < b x
  · let s := amplitudeHeatTime (b x)
    have hs : s ≠ 0 := by
      intro h
      exact (sq_pos_of_ne_zero hx.ne').ne' (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) h)
    let a := fderiv ℝ (fun y ↦ (b y)^2) x (Pi.single i 1)
    have eη : η = actualHeatLaw hs (κ x) := latentHeatKernel_eq_actualHeatLaw hb.continuous.measurable κ x hx
    have eW : W = fun z ↦ observationPredictor (gaussianHeatObservation s hs)
        (κ x) (fun y ↦ v i (x,y) j) z-a*gaussianObservedScore hs (κ x) j z :=
      funext (fun z ↦ gaussianHeatedVelocity_positive κ v i x z hx j)
    rw [eη,eW]
    have H := gaussian_tilted_sq_le hs (κ x) mv iv j ij a
    have aEq : a = 2*b x*sourceDirectional (Pi.single i 1) b x := by
      simpa [a,sourceDirectional] using congrFun (squared_cutoff_directional (Pi.single i 1) 1 hb) x
    have E : 2*a^2*((2*(s:ℝ))⁻¹) = 4*(sourceDirectional (Pi.single i 1) b x)^2 := by
      rw [aEq,show (s:ℝ) = (b x)^2 from rfl]
      field_simp [hx.ne']
      ring
    exact ⟨H.1,H.2.trans_eq (by rw [E])⟩
  · have z : b x = 0 := le_antisymm (not_lt.mp hx) (hb0 x)
    have eη : η = κ x := latentHeatKernel_apply_zero hb.continuous.measurable κ (heatNoise q 1) x z
    have eW : W = fun y ↦ v i (x,y) j := funext fun y ↦ by simp [W,gaussianHeatedVelocity_zero κ v i x y z]
    rw [eη,eW]
    have J : 0 ≤ ∫ y, (v i (x,y) j)^2 ∂κ x := integral_nonneg fun y ↦ sq_nonneg _
    exact ⟨iv,by linarith [sq_nonneg (sourceDirectional (Pi.single i 1) b x)]⟩

theorem gaussianHeatedVelocity_phase_memLp {d q : ℕ} {Ω : Set (Coord d)}
    {b : Coord d → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x) (hbc : HasCompactSupport b)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    (i : Fin d) (j : Fin q) (mv : Measurable (v i)) :
    MemLp (fun p ↦ gaussianHeatedVelocity b κ v i p j) 2
      (phaseMeasure Ω (latentHeatKernel b κ (heatNoise q 1))) := by
  letI := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  let η := latentHeatKernel b κ (heatNoise q 1)
  letI : IsMarkovKernel η := latentHeatKernel_markov hb.continuous.measurable κ (heatNoise q 1)
  let μ : Measure (Coord d) := volume.restrict Ω
  let W (p : Phase d q) := gaussianHeatedVelocity b κ v i p j
  have MW : Measurable W := (measurable_pi_apply j).comp (gaussianHeatedVelocity_measurable hb κ i mv)
  have old := admissible_coordinate_memLp hv i j
  have O := (memLp_two_iff_integrable_sq old.aestronglyMeasurable).mp old
  have AE := ((Measure.integrable_compProd_iff O.aestronglyMeasurable).mp O).1
  have mV (x : Coord d) : Measurable (fun y ↦ v i (x,y) j) :=
    (measurable_pi_apply j).comp (mv.comp (measurable_const.prodMk measurable_id))
  have B : ∀ᵐ x ∂μ,
      Integrable (fun z ↦ W (x,z)^2) (η x) ∧
      (∫ z, W (x,z)^2 ∂η x) ≤
        2*(∫ y, (v i (x,y) j)^2 ∂κ x)+4*(sourceDirectional (Pi.single i 1) b x)^2 := by
    filter_upwards [AE,hκ] with x hx hxD
    have V := (memLp_two_iff_integrable_sq (mV x).aestronglyMeasurable).mpr hx
    have Y := compact_support_coordinate_memLp (κ x) hD hxD j
    obtain ⟨W2,L⟩ := gaussianHeatedVelocity_fiber_L2 hb hb0 κ i j x (mV x) V Y
    exact ⟨(memLp_two_iff_integrable_sq W2.aestronglyMeasurable).mp W2,L⟩
  have O' := integral_fiber_integrable O
  let dB := sourceDirectional (Pi.single i 1) b
  have DC : Continuous dB := (sourceDirectional_smooth _ hb).continuous
  have DK : HasCompactSupport dB := hbc.fderiv_apply ℝ _
  have G : Integrable (fun x ↦ 4*(dB x)^2) μ := by
    have K : HasCompactSupport (fun x ↦ 4*(dB x)^2) :=
      DK.mono (fun x hx h ↦ hx (by simp [h]))
    exact (continuous_const.mul (DC.pow 2)).integrable_of_hasCompactSupport K
  have MW2 := MW.pow_const 2
  have Ms : Measurable (fun x : Coord d ↦ ∫ z, W (x,z)^2 ∂η x) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=η)
      (f:=fun x z ↦ W (x,z)^2) MW2.stronglyMeasurable).measurable
  have L : Integrable (fun x : Coord d ↦ ∫ z, W (x,z)^2 ∂η x) μ := by
    apply ((O'.const_mul 2).add G).mono' Ms.aestronglyMeasurable
    filter_upwards [B] with x hx
    change |∫ z, W (x,z)^2 ∂η x| ≤ _
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hx.2
  apply (memLp_two_iff_integrable_sq MW.aestronglyMeasurable).mpr
  apply (Measure.integrable_compProd_iff MW2.aestronglyMeasurable).mpr
  refine ⟨B.mono (fun _ hx ↦ hx.1),?_⟩
  have EQ (x : Coord d) (z : Coord q) : ‖W (x,z)^2‖ = W (x,z)^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simpa only [EQ] using L

#print axioms gaussianHeatedVelocity_fiber_L2
#print axioms gaussianHeatedVelocity_phase_memLp
end
end WassersteinHarmonicMapUniqueness
