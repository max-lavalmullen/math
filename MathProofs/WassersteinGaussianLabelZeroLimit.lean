import MathProofs.WassersteinGaussianHeatPredictionLimit
import MathProofs.WassersteinGaussianLabelDissipationInterval

/-! The actual smoothed Radon–Nikodym label-square statistic
converges to the original second moment, even for singular laws. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem realHeatLabelStatistic_eq_amplitude_defect {q : ℕ} (μ ν : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) :
    realHeatLabelStatistic μ ν t =
      (∫ y,(mixtureLabel μ ν y)^2 ∂equalMixture μ ν) -
      amplitudeHeatDefect (equalMixture μ ν) (mixtureLabel μ ν) (Real.sqrt t) := by
  let b := Real.sqrt t
  have hb : 0 < b := Real.sqrt_pos.mpr ht
  let s := amplitudeHeatTime b
  have hs : s ≠ 0 := fun e ↦ (sq_pos_of_ne_zero hb.ne').ne'
    (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) e)
  have E : Real.toNNReal t = s := by
    apply NNReal.coe_injective
    change (Real.toNNReal t:ℝ) = (Real.sqrt t)^2
    rw [Real.coe_toNNReal t ht.le,Real.sq_sqrt ht.le]
  let k := gaussianHeatObservation (q:=q) s hs
  let M := equalMixture μ ν
  let h := mixtureLabel μ ν
  have te (ξ : Measure (HeatCoord q)) (z : HeatCoord q) :
      realHeatDensity ξ t z = observationDensity k ξ z := by
    have W := realHeatDensity_eq_observation ξ ht z
    unfold observationDensity at W ⊢
    change _ = ∫ y,gaussianHeatDensity (Real.toNNReal t) (y,z) ∂ξ at W
    rw [E] at W
    exact W
  change realHeatLabelStatistic μ ν t = _ - amplitudeHeatDefect M h b
  rw [amplitudeHeatDefect,dif_pos hb,sub_sub_cancel]
  unfold realHeatLabelStatistic
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    change ((1/2:ℝ)*realHeatDensity μ t z)^2/realHeatDensity M t z =
      (observationFlux k M h z)^2/observationDensity k M z
    rw [te,te]
    congr 2
    have G := gaussianActualLabel_flux hs μ ν (g:=fun _ ↦ 1) measurable_const (integrable_const _) z
    exact (by simpa only [mul_one,observationDensity,observationFlux,k,M,h] using G.symm)

theorem realHeatLabelStatistic_tendsto_original {q : ℕ} (μ ν : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Tendsto (realHeatLabelStatistic μ ν) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y,(mixtureLabel μ ν y)^2 ∂equalMixture μ ν)) := by
  let M := equalMixture μ ν
  let l := mixtureLabel μ ν
  let L := ∫ y,(l y)^2 ∂M
  have ml : Measurable l := measurable_mixtureLabel μ ν
  have il : MemLp l 2 M :=
    MemLp.of_bound ml.aestronglyMeasurable 1 ((mixtureLabel_bounds μ ν).mono fun y hy ↦ by
      change |l y| ≤ _
      rw [abs_of_nonneg hy.1]
      exact hy.2)
  have sqrtL : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H : Tendsto Real.sqrt (𝓝 (0:ℝ)) (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt
    rw [Real.sqrt_zero] at H
    exact H.mono_left nhdsWithin_le_nhds
  have W := tendsto_const_nhds (x:=L) |>.sub ((amplitudeHeatDefect_tendsto_zero M ml il).comp sqrtL)
  have eq : (fun t : ℝ ↦ L-amplitudeHeatDefect M l (Real.sqrt t)) =ᶠ[𝓝[>] (0:ℝ)] realHeatLabelStatistic μ ν := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (realHeatLabelStatistic_eq_amplitude_defect μ ν ht).symm
  simpa only [sub_zero] using W.congr' eq

#print axioms realHeatLabelStatistic_tendsto_original
end
end WassersteinHarmonicMapUniqueness
