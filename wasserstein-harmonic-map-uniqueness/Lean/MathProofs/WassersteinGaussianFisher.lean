import MathProofs.WassersteinGaussianJointMoments

/-! Exact q/(2s) Fisher information bound from conditional contraction
of the observed Gaussian score. The starting law may be singular. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem integral_condExp_sq_le {X : Type*} {m m₀ : MeasurableSpace X} {J : @Measure X m₀}
    [IsFiniteMeasure J] (hm : m ≤ m₀) {f : X → ℝ} (hf : MemLp f 2 J) :
    (∫ p, (J[f|m] p)^2 ∂J) ≤ ∫ p, (f p)^2 ∂J := by
  let V : Lp ℝ 2 J := hf.toLp f
  let W : Lp ℝ 2 J := condExpL2 ℝ ℝ hm V
  have hW : W =ᵐ[J] J[f|m] := hf.condExpL2_ae_eq_condExp' (𝕜 := ℝ) hm (hf.integrable (by norm_num))
  have hV : V =ᵐ[J] f := hf.coeFn_toLp
  have hp : ‖W‖^2 ≤ ‖V‖^2 := by
    have h := norm_condExpL2_coe_le (𝕜 := ℝ) hm V
    nlinarith [norm_nonneg W,norm_nonneg V]
  rw [l2_norm_sq_eq_integral_general,l2_norm_sq_eq_integral_general] at hp
  have hW₂ : (fun p ↦ W p ^ 2) =ᵐ[J] fun p ↦ (J[f|m] p)^2 :=
    hW.mono (fun p h ↦ congrArg (fun r : ℝ ↦ r^2) h)
  have hV₂ : (fun p ↦ V p ^ 2) =ᵐ[J] fun p ↦ f p ^ 2 :=
    hV.mono (fun p h ↦ congrArg (fun r : ℝ ↦ r^2) h)
  rwa [integral_congr_ae hW₂, integral_congr_ae hV₂] at hp

variable {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
variable (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]

def gaussianObservedScore (j : Fin q) (z : HeatCoord q) : ℝ :=
  (2 * (s : ℝ))⁻¹ * (observationPredictor (gaussianHeatObservation s hs) μ (fun y ↦ y j) z - z j)

theorem gaussianObservedScore_measurable (j : Fin q) : Measurable (gaussianObservedScore hs μ j) := by
  exact measurable_const.mul ((observation_predictor_measurable _ μ (measurable_pi_apply j)).sub
    (measurable_pi_apply j))

theorem gaussianObservedScore_deriv (j : Fin q) (z : HeatCoord q)
    (h : Integrable (fun y : HeatCoord q ↦ y j) μ) :
    deriv (fun t ↦ Real.log (observationDensity (gaussianHeatObservation s hs) μ
        (Function.update z j t))) (z j) = gaussianObservedScore hs μ j z := by
  rw [(gaussian_log_score hs μ z j h).deriv]
  unfold gaussianObservedScore
  ring

theorem gaussianObservedScore_condExp (j : Fin q)
    (h : MemLp (fun y : HeatCoord q ↦ y j) 2 μ) :
    (gaussianObsJoint hs μ)[gaussianNoiseScore (s := s) j
        | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[gaussianObsJoint hs μ]
      (fun p ↦ gaussianObservedScore hs μ j p.2) := by
  let J := gaussianObsJoint hs μ
  let F : HeatCoord q × HeatCoord q → ℝ := fun p ↦ p.1 j
  let U : HeatCoord q × HeatCoord q → ℝ := fun p ↦ p.2 j
  let c : ℝ := (2 * (s : ℝ))⁻¹
  have hm := (measurable_snd : Measurable (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q)).comap_le
  let m := MeasurableSpace.comap (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q) inferInstance
  have hU : @Measurable (HeatCoord q × HeatCoord q) ℝ m _ U :=
    (measurable_pi_apply j).comp (Measurable.of_comap_le le_rfl)
  have hFi : Integrable F J := (jointLatent_memLp hs μ j h).integrable (by norm_num)
  have hUi : Integrable U J := (jointObserved_memLp hs μ j h).integrable (by norm_num)
  have hUeq : J[U|m] = U := condExp_of_stronglyMeasurable hm hU.stronglyMeasurable hUi
  have hFeq := gaussian_flux_conditional hs μ (measurable_pi_apply j)
    (h.integrable (by norm_num))
  change J[c • (F - U)|m] =ᵐ[J] _
  refine (condExp_smul c (F-U) m).trans ?_
  filter_upwards [condExp_sub hFi hUi m,hFeq] with p hp hq
  change c * (J[F-U|m] p) = gaussianObservedScore hs μ j p.2
  rw [hp,Pi.sub_apply,hUeq]
  change observationPredictor (gaussianHeatObservation s hs) μ (fun y ↦ y j) p.2 =
    J[F|m] p at hq
  rw [← hq]
  rfl

theorem gaussian_fisher_coordinate (j : Fin q)
    (h : MemLp (fun y : HeatCoord q ↦ y j) 2 μ) :
    (∫ z, observationDensity (gaussianHeatObservation s hs) μ z *
      (gaussianObservedScore hs μ j z)^2) ≤ (2 * (s : ℝ))⁻¹ := by
  let J := gaussianObsJoint hs μ
  have hm := (measurable_snd : Measurable (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q)).comap_le
  have C := integral_condExp_sq_le hm (jointNoiseScore_memLp hs μ j)
  have hcond := gaussianObservedScore_condExp hs μ j h
  have hce : (fun p ↦ (J[gaussianNoiseScore (s := s) j | MeasurableSpace.comap Prod.snd inferInstance] p)^2) =ᵐ[J]
      fun p ↦ (gaussianObservedScore hs μ j p.2)^2 :=
    hcond.mono (fun p hp ↦ congrArg (fun x : ℝ ↦ x^2) hp)
  rw [integral_congr_ae hce,jointNoiseScore_sq hs μ j] at C
  have H := integral_map (μ := J) measurable_snd.aemeasurable
    (f := fun z ↦ (gaussianObservedScore hs μ j z)^2)
    ((gaussianObservedScore_measurable hs μ j).pow_const 2).aestronglyMeasurable
  change (∫ z, (gaussianObservedScore hs μ j z)^2 ∂
    (observationJoint (gaussianHeatObservation s hs) μ).map Prod.snd) = _ at H
  rw [observationJoint_snd, integral_withDensity_eq_integral_toReal_smul
    (observation_density_measurable _ μ).ennreal_ofReal
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))] at H
  simp only [ENNReal.toReal_ofReal (density_nonnegative _ μ _), smul_eq_mul] at H
  rw [H]
  exact C

theorem gaussian_fisher_sum (h : ∀ j, MemLp (fun y : HeatCoord q ↦ y j) 2 μ) :
    (∑ j : Fin q, ∫ z, observationDensity (gaussianHeatObservation s hs) μ z *
      (gaussianObservedScore hs μ j z)^2) ≤ (q : ℝ) / (2 * (s : ℝ)) := by
  calc
    _ ≤ ∑ _j : Fin q, (2 * (s : ℝ))⁻¹ :=
      Finset.sum_le_sum (fun j _ ↦ gaussian_fisher_coordinate hs μ j (h j))
    _ = _ := by simp [div_eq_mul_inv]

#print axioms gaussianObservedScore_condExp
#print axioms gaussian_fisher_sum
end
end WassersteinHarmonicMapUniqueness
