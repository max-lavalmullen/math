import MathProofs.WassersteinGaussianHeatedL2
import MathProofs.WassersteinPhaseNoiseFubini
import MathProofs.WassersteinHeatAdmissible

/-! Global conditional pairing for the actual tilted velocity. The
fixed-source identities are integrated over the real phase law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianHeatedVelocity_phase_pairing {d q : ℕ} {Ω : Set (Coord d)}
    {b : Coord d → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x) (hbc : HasCompactSupport b)
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    (i : Fin d) (j : Fin q) (mv : Measurable (v i))
    {g : Phase d q → ℝ} (mg : Measurable g)
    (ig : MemLp g 2 (phaseMeasure Ω (latentHeatKernel b κ (heatNoise q 1)))) :
    (∫ z, gaussianHeatedVelocity b κ v i z j*g z
      ∂phaseMeasure Ω (latentHeatKernel b κ (heatNoise q 1))) =
      ∫ p, latentHeatVelocity b v i p j*g (latentPhaseMap b p)
        ∂((phaseMeasure Ω κ).prod (heatNoise q 1)) := by
  let ν := heatNoise q 1
  letI : IsProbabilityMeasure ν := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  let k := latentHeatKernel b κ ν
  letI : IsMarkovKernel k := latentHeatKernel_markov hb.continuous.measurable κ ν
  let ρ := phaseMeasure Ω κ
  let θ := phaseMeasure Ω k
  let μ : Measure (Coord d) := volume.restrict Ω
  let W (p : Phase d q) := gaussianHeatedVelocity b κ v i p j
  let F (p : Phase d q × Coord q) := latentHeatVelocity b v i p j*g (latentPhaseMap b p)
  let T := latentPhaseMap (q:=q) b
  have hT : MeasurePreserving T (ρ.prod ν) θ := ⟨latentPhaseMap_measurable hb.continuous.measurable,
    (latentHeatKernel_phase_map hb.continuous.measurable κ ν Ω).symm⟩
  have mgT : Measurable (g ∘ T) := mg.comp hT.measurable
  have iW := gaussianHeatedVelocity_phase_memLp hb hb0 hbc κ hv hD hκ i j mv
  have iL : Integrable (fun z ↦ W z*g z) θ := iW.integrable_mul ig
  have hL := latentHeatVelocity_coordinate_memLp
    (ν:=ν) (heatNoise_eval_memLp (show (1:ℝ≥0) ≠ 0 by norm_num)) hv (hb.of_le (by simp)) hbc i j
  have iR : Integrable F (ρ.prod ν) := hL.integrable_mul (ig.comp_measurePreserving hT)
  have mc : Measurable (fun p : Phase d q × Coord q ↦ fderiv ℝ b p.1.1 (Pi.single i 1)) :=
    (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
      (hb.continuous_fderiv (by simp))).comp (continuous_fst.comp continuous_fst)).measurable
  have mF : Measurable F :=
    ((((measurable_pi_apply j).comp mv).comp measurable_fst).add
      (mc.mul ((measurable_pi_apply j).comp measurable_snd))).mul mgT
  have O := admissible_coordinate_memLp hv i j
  have O2 := (memLp_two_iff_integrable_sq O.aestronglyMeasurable).mp O
  have gg := (memLp_two_iff_integrable_sq ig.aestronglyMeasurable).mp ig
  have AE₁ := ((Measure.integrable_compProd_iff O2.aestronglyMeasurable).mp O2).1
  have AE₂ := ((Measure.integrable_compProd_iff gg.aestronglyMeasurable).mp gg).1
  change (∫ z, W z*g z ∂θ) = ∫ p, F p ∂ρ.prod ν
  have EL : (∫ z, W z*g z ∂θ) = ∫ x, ∫ z, W (x,z)*g (x,z) ∂k x ∂μ :=
    Measure.integral_compProd iL
  have ER : (∫ p, F p ∂ρ.prod ν) =
      ∫ x, ∫ p : Coord q × Coord q, F ((x,p.1),p.2) ∂((κ x).prod ν) ∂μ :=
    integral_phaseNoise_fibers μ κ ν F mF iR
  rw [EL,ER]
  apply integral_congr_ae
  filter_upwards [AE₁,AE₂,hκ] with x hx hg hxD
  have mV : Measurable (fun y ↦ v i (x,y) j) :=
    (measurable_pi_apply j).comp (mv.comp (measurable_const.prodMk measurable_id))
  have mG : Measurable (fun z ↦ g (x,z)) := mg.comp (measurable_const.prodMk measurable_id)
  have iV := (memLp_two_iff_integrable_sq mV.aestronglyMeasurable).mpr hx
  have iG := (memLp_two_iff_integrable_sq mG.aestronglyMeasurable).mpr hg
  have iY := compact_support_coordinate_memLp (κ x) hD hxD j
  exact gaussianHeatedVelocity_fiber_pairing hb hb0 κ i j x mV iV iY mG iG

#print axioms gaussianHeatedVelocity_phase_pairing
end
end WassersteinHarmonicMapUniqueness
