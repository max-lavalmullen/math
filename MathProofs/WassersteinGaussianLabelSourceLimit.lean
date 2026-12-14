import MathProofs.WassersteinGaussianLabelZeroLimit
import MathProofs.WassersteinGaussianLabelDyadicMass

/-! Return to the unsmoothed label statistic on finite-volume source
subsets in L¹, not just pointwise in the latent probability law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem dyadicHeatTime_tendsto_zero : Tendsto dyadicHeatTime atTop (𝓝[>] (0:ℝ)) := by
  rw [nhdsWithin, tendsto_inf]
  exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    tendsto_principal.mpr (Eventually.of_forall dyadicHeatTime_pos)⟩

def rawSourceLabelStatistic {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) (x : Coord d) : ℝ :=
  ∫ y,(mixtureLabel (μ x) (ν x) y)^2 ∂equalMixture (μ x) (ν x)

theorem rawSourceLabelStatistic_measurable {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν] :
    Measurable (rawSourceLabelStatistic μ ν) := by
  apply measurable_of_tendsto_metrizable
    (fun n ↦ realHeatLabelStatistic_source_measurable μ ν (dyadicHeatTime n))
  exact tendsto_pi_nhds.mpr fun x ↦
    (realHeatLabelStatistic_tendsto_original (μ x) (ν x)).comp dyadicHeatTime_tendsto_zero

theorem rawSourceLabelStatistic_bound {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν] (x : Coord d) :
    0 ≤ rawSourceLabelStatistic μ ν x ∧ rawSourceLabelStatistic μ ν x ≤ 1 := by
  let M := equalMixture (μ x) (ν x)
  let l := mixtureLabel (μ x) (ν x)
  have ml : Measurable l := measurable_mixtureLabel _ _
  have b : ∀ᵐ y ∂M, (l y)^2 ≤ 1 := (mixtureLabel_bounds (μ x) (ν x)).mono fun y hy ↦ by
    simpa using pow_le_pow_left₀ hy.1 hy.2 2
  have I : Integrable (fun y ↦ (l y)^2) M := by
    apply (integrable_const (1:ℝ)).mono' (ml.pow_const 2).aestronglyMeasurable
    filter_upwards [b] with y hy
    change |(l y)^2| ≤ 1
    rwa [abs_of_nonneg (sq_nonneg _)]
  refine ⟨integral_nonneg fun y ↦ sq_nonneg _,?_⟩
  exact (integral_mono_ae I (integrable_const _) b).trans_eq (by simp)

theorem realHeatLabelStatistic_source_L1 {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    (U : Set (Coord d)) (hUf : volume U ≠ ⊤) :
    Tendsto (fun t ↦ ∫ x in U, |realHeatLabelStatistic (μ x) (ν x) t-rawSourceLabelStatistic μ ν x|)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let V := (volume : Measure (Coord d)).restrict U
  haveI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact hUf.lt_top⟩
  let F (t : ℝ) (x : Coord d) := |realHeatLabelStatistic (μ x) (ν x) t-rawSourceLabelStatistic μ ν x|
  have meas (t : ℝ) : Measurable (F t) :=
    ((realHeatLabelStatistic_source_measurable μ ν t).sub (rawSourceLabelStatistic_measurable μ ν)).abs
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have idem (x : Coord d) : Tendsto (fun t ↦ F t x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have A := (realHeatLabelStatistic_tendsto_original (μ x) (ν x)).sub
      (tendsto_const_nhds (x:=rawSourceLabelStatistic μ ν x))
    change Tendsto (fun t ↦ realHeatLabelStatistic (μ x) (ν x) t-rawSourceLabelStatistic μ ν x)
      (𝓝[>] (0:ℝ)) (𝓝 (rawSourceLabelStatistic μ ν x-rawSourceLabelStatistic μ ν x)) at A
    simpa only [sub_self,abs_zero] using A.abs
  have hh := tendsto_integral_filter_of_dominated_convergence (μ:=V) (F:=F)
    (f:=fun _ ↦ (0:ℝ)) (bound:=fun _ ↦ (2:ℝ))
    (Eventually.of_forall fun t ↦ (meas t).aestronglyMeasurable)
    (pos.mono fun t ht ↦ Eventually.of_forall fun x ↦ by
      obtain ⟨p,q⟩ := realHeatLabelStatistic_bounds (μ x) (ν x) ht
      obtain ⟨r,s⟩ := rawSourceLabelStatistic_bound μ ν x
      change ‖|realHeatLabelStatistic (μ x) (ν x) t-rawSourceLabelStatistic μ ν x|‖ ≤ 2
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg p,abs_of_nonneg r]; linarith))
    (integrable_const _) (Eventually.of_forall idem)
  simpa only [integral_zero] using hh

#print axioms realHeatLabelStatistic_source_L1
end
end WassersteinHarmonicMapUniqueness
