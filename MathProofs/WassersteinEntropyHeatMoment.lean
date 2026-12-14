import MathProofs.WassersteinEntropyGaussianSlice
import MathProofs.WassersteinGaussianJointMoments

/-! The target second moment stays bounded at the zero-heat endpoint;
the actual convolution has total mass one and an integrable second moment. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
variable (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]

abbrev actualHeatDensity := observationDensity (gaussianHeatObservation s hs) μ
abbrev actualHeatLaw := (gaussianObsJoint hs μ).map Prod.snd

theorem actualHeatLaw_integral (f : HeatCoord q → ℝ) :
    (∫ z, f z ∂actualHeatLaw hs μ) = ∫ z, actualHeatDensity hs μ z * f z := by
  rw [actualHeatLaw,gaussianObsJoint,observationJoint_snd, integral_withDensity_eq_integral_toReal_smul
    (observation_density_measurable _ μ).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonnegative _ μ _),smul_eq_mul]

theorem actualHeatLaw_integrable_iff (f : HeatCoord q → ℝ) :
    Integrable f (actualHeatLaw hs μ) ↔ Integrable (fun z ↦ actualHeatDensity hs μ z * f z) volume := by
  rw [actualHeatLaw,gaussianObsJoint,observationJoint_snd]
  simpa only [ENNReal.toReal_ofReal (density_nonnegative _ μ _),smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (μ := volume)
      (observation_density_measurable (gaussianHeatObservation s hs) μ).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g := f))

theorem actualHeatLaw_mass : Integrable (actualHeatDensity hs μ) volume ∧
    (∫ z, actualHeatDensity hs μ z) = 1 := by
  let J := gaussianObsJoint hs μ
  have hu : J univ = 1 := by
    have e := congrArg (fun n : Measure (HeatCoord q) ↦ n univ)
      (observationJoint_fst (gaussianHeatObservation s hs) μ)
    change (J.map Prod.fst) univ = μ univ at e
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at e
    exact e.trans (measure_univ (μ := μ))
  haveI : IsProbabilityMeasure J := ⟨hu⟩
  haveI : IsProbabilityMeasure (actualHeatLaw hs μ) := ⟨by
    change (J.map Prod.snd) univ = 1
    rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,hu]⟩
  refine ⟨?_,?_⟩
  · simpa only [mul_one] using (actualHeatLaw_integrable_iff hs μ (fun _ ↦ 1)).mp (integrable_const 1)
  · simpa only [mul_one,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      (actualHeatLaw_integral hs μ (fun _ ↦ 1)).symm

theorem actualHeatLaw_second_moment {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) :
    Integrable (fun z ↦ actualHeatDensity hs μ z * heatNormSq z) volume ∧
    (∫ z, actualHeatDensity hs μ z * heatNormSq z) ≤ 2*R + 4*(q:ℝ)*(s:ℝ) := by
  let J := gaussianObsJoint hs μ
  have ms : Measurable (heatNormSq (q:=q)) :=
    Finset.measurable_sum _ (fun j _ ↦ (measurable_pi_apply j).pow_const 2)
  have hmi (j : Fin q) : MemLp (fun y : HeatCoord q ↦ y j) 2 μ := by
    apply MemLp.of_bound (measurable_pi_apply j).aestronglyMeasurable (Real.sqrt R)
    filter_upwards [hu] with y hy
    have h : (y j)^2 ≤ R := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i))
      (Finset.mem_univ j)).trans hy
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  have IL : Integrable (fun p : HeatCoord q × HeatCoord q ↦ heatNormSq p.1) J := by
    unfold heatNormSq
    exact integrable_finset_sum _ fun j _ ↦
      (memLp_two_iff_integrable_sq (jointLatent_memLp hs μ j (hmi j)).aestronglyMeasurable).mp
        (jointLatent_memLp hs μ j (hmi j))
  have IO : Integrable (fun p : HeatCoord q × HeatCoord q ↦ heatNormSq p.2) J := by
    unfold heatNormSq
    exact integrable_finset_sum _ fun j _ ↦
      (memLp_two_iff_integrable_sq (jointObserved_memLp hs μ j (hmi j)).aestronglyMeasurable).mp
        (jointObserved_memLp hs μ j (hmi j))
  have ID (j : Fin q) : Integrable (fun p : HeatCoord q × HeatCoord q ↦ (p.2 j-p.1 j)^2) J :=
    (memLp_two_iff_integrable_sq (jointDisplacement_memLp hs μ j).aestronglyMeasurable).mp (jointDisplacement_memLp hs μ j)
  refine ⟨(actualHeatLaw_integrable_iff hs μ _).mp
      ((integrable_map_measure ms.aestronglyMeasurable measurable_snd.aemeasurable).mpr IO),?_⟩
  rw [← actualHeatLaw_integral hs μ, integral_map measurable_snd.aemeasurable ms.aestronglyMeasurable]
  have H : ∀ p : HeatCoord q × HeatCoord q, heatNormSq p.2 ≤ 2*heatNormSq p.1 + 2*∑ j,(p.2 j-p.1 j)^2 := by
    intro p
    linarith [gaussian_sq_displacement_lower p.1 p.2]
  have I := integral_mono IO ((IL.const_mul 2).add ((integrable_finset_sum _ fun j _ ↦ ID j).const_mul 2)) H
  change (∫ x, heatNormSq x.2 ∂J) ≤
    ∫ x, 2*heatNormSq x.1 + 2*∑ j,(x.2 j-x.1 j)^2 ∂J at I
  rw [integral_add (IL.const_mul 2) ((integrable_finset_sum _ fun j _ ↦ ID j).const_mul 2),
    integral_const_mul,integral_const_mul,integral_finset_sum _ (fun j _ ↦ ID j)] at I
  have EQ (j : Fin q) : (∫ p : HeatCoord q × HeatCoord q, (p.2 j-p.1 j)^2 ∂J) = 2*(s:ℝ) :=
    jointDisplacement_sq hs μ j
  simp_rw [EQ] at I
  have hL : (∫ p : HeatCoord q × HeatCoord q, heatNormSq p.1 ∂J) ≤ R := by
    have hmap : J.map Prod.fst = μ := observationJoint_fst _ _
    rw [← integral_map measurable_fst.aemeasurable ms.aestronglyMeasurable,hmap]
    have ii := (integrable_map_measure ms.aestronglyMeasurable (μ := J) measurable_fst.aemeasurable).mpr IL
    rw [hmap] at ii
    simpa using integral_mono_ae ii (integrable_const R) hu
  refine I.trans ?_
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin, nsmul_eq_mul]
  linarith
#print axioms actualHeatLaw_mass
#print axioms actualHeatLaw_second_moment
end
end WassersteinHarmonicMapUniqueness
