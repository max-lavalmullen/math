import MathProofs.WassersteinObservationPredictor
import MathProofs.WassersteinKineticMinimum

/-! The kinetic defect is the actual conditional prediction error for
every scalar coordinate, with the observed quotient and both marginals. -/
open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

theorem l2_norm_sq_eq_integral_general (J : Measure Y) (W : Lp ℝ 2 J) :
    ‖W‖ ^ 2 = ∫ z, W z ^ 2 ∂J := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z ↦ by
    change inner ℝ (W z) (W z) = W z ^ 2
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

variable {ν : Measure Z} (k : ObservationDensity (Y := Y) ν)
variable (μ : Measure Y) [IsFiniteMeasure μ] [SigmaFinite ν]

theorem observation_kinetic_defect {f : Y → ℝ} (hf : Measurable f) (h2 : MemLp f 2 μ)
    (ρpos : ∀ z, 0 < observationDensity k μ z) :
    (∫ y, f y ^ 2 ∂μ) -
      (∫ z, (observationFlux k μ f z)^2 / observationDensity k μ z ∂ν) =
     ∫ p, (f p.1 - observationPredictor k μ f p.2)^2 ∂observationJoint k μ := by
  let J := observationJoint k μ
  have hm := (measurable_snd : Measurable (Prod.snd : Y × Z → Z)).comap_le
  let F : Y × Z → ℝ := fun p ↦ f p.1
  let U : Y × Z → ℝ := fun p ↦ observationPredictor k μ f p.2
  have hfJ : MemLp F 2 J := by
    have hh : MemLp f 2 (J.map Prod.fst) := by rw [observationJoint_fst]; exact h2
    have ha : AEStronglyMeasurable F J := (hf.comp measurable_fst).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq ha).mpr
    exact (integrable_map_measure ((hf.pow_const 2).aestronglyMeasurable)
      measurable_fst.aemeasurable).mp ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hh)
  have hiJ : Integrable F J := hfJ.integrable (by norm_num)
  let V : Lp ℝ 2 J := hfJ.toLp F
  let W : Lp ℝ 2 J := condExpL2 ℝ ℝ hm V
  have hev : V =ᵐ[J] F := hfJ.coeFn_toLp
  have hew : W =ᵐ[J] U :=
    (hfJ.condExpL2_ae_eq_condExp' (𝕜 := ℝ) hm hiJ).trans
      (predictor_is_condExp k μ hf (h2.integrable (by norm_num)) ρpos).symm
  have hr : (fun p ↦ (V - W) p ^ 2) =ᵐ[J] fun p ↦ (F p - U p)^2 := by
    filter_upwards [Lp.coeFn_sub V W,hev,hew] with p hp hp₁ hp₂
    change (V - W) p = V p - W p at hp
    rw [hp,hp₁,hp₂]
  have he := conditional_kinetic_defect_l2 (E := ℝ) hm V
  change ‖V‖ ^ 2 - ‖W‖ ^ 2 = ‖V - W‖ ^ 2 at he
  have hev2 : (fun p ↦ V p ^ 2) =ᵐ[J] fun p ↦ F p ^ 2 :=
    hev.mono (fun p h ↦ congrArg (fun x : ℝ ↦ x^2) h)
  have hew2 : (fun p ↦ W p ^ 2) =ᵐ[J] fun p ↦ U p ^ 2 :=
    hew.mono (fun p h ↦ congrArg (fun x : ℝ ↦ x^2) h)
  rw [l2_norm_sq_eq_integral_general,l2_norm_sq_eq_integral_general,l2_norm_sq_eq_integral_general,
    integral_congr_ae hev2, integral_congr_ae hew2, integral_congr_ae hr] at he
  have hfm : AEStronglyMeasurable (fun y ↦ f y ^ 2) (J.map Prod.fst) :=
    (hf.pow_const 2).aestronglyMeasurable
  have hum : AEStronglyMeasurable (fun z ↦ (observationPredictor k μ f z)^2) (J.map Prod.snd) :=
    ((observation_predictor_measurable k μ hf).pow_const 2).aestronglyMeasurable
  change (∫ p, f p.1 ^ 2 ∂J) - (∫ p, (observationPredictor k μ f p.2)^2 ∂J) =
    ∫ p, (F p - U p)^2 ∂J at he
  rw [← integral_map measurable_fst.aemeasurable hfm, ← integral_map measurable_snd.aemeasurable hum,
    observationJoint_fst, observationJoint_snd,
    integral_withDensity_eq_integral_toReal_smul (observation_density_measurable k μ).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at he
  have hp (z : Z) :
      (ENNReal.ofReal (observationDensity k μ z)).toReal • (observationPredictor k μ f z)^2 =
        (observationFlux k μ f z)^2 / observationDensity k μ z := by
    rw [ENNReal.toReal_ofReal (density_nonnegative k μ z),smul_eq_mul,observationPredictor]
    field_simp [(ρpos z).ne'] <;> ring
  simp_rw [hp] at he
  exact he

#print axioms observation_kinetic_defect
end
end WassersteinHarmonicMapUniqueness
