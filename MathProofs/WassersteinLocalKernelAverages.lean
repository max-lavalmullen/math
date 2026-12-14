import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Moving probability measures: local small-set control plus a far-tail
estimate suffices to recover a bounded Borel datum from its Lebesgue-point
averages. No uniform pointwise density bound is assumed. -/
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem varying_probability_integral_of_small_deviations {I X : Type*} [MeasurableSpace X]
    {l : Filter I} (μ : I → Measure X) (pm : ∀ i, IsProbabilityMeasure (μ i))
    {f : X → ℝ} (mf : Measurable f) {b M : ℝ} (bf : ∀ x, ‖f x-b‖ ≤ M)
    (small : ∀ t > 0, Tendsto (fun i ↦ (μ i).real {x | t ≤ ‖f x-b‖}) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε e0
  let B := {x | ε/2 ≤ ‖f x-b‖}
  have bm : MeasurableSet B := measurableSet_le measurable_const (mf.sub measurable_const).norm
  let C := max M 1
  have c0 : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have lB : Tendsto (fun i ↦ (μ i).real B) l (𝓝 0) := small (ε/2) (by positivity)
  have evt := lB.eventually (Iio_mem_nhds (show 0 < ε/(2*C) by positivity))
  filter_upwards [evt] with i hi
  letI := pm i
  have ifb : Integrable (fun x ↦ f x-b) (μ i) :=
    Integrable.of_bound (mf.sub measurable_const).aestronglyMeasurable M (ae_of_all _ bf)
  have iff : Integrable f (μ i) := by
    convert ifb.add (integrable_const b) using 1
    ext x
    simp
  have bound (x : X) : ‖f x-b‖ ≤ ε/2 + B.indicator (fun _ ↦ C) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact (bf x).trans ((le_max_left M 1).trans (le_add_of_nonneg_left (by positivity)))
    · rw [indicator_of_notMem hx,add_zero]
      exact (lt_of_not_ge hx).le
  rw [dist_eq_norm]
  calc
    _ = ‖∫ x, (f x - b) ∂μ i‖ := by
      rw [integral_sub iff (integrable_const _),integral_const,
        measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    _ ≤ ∫ x, ‖f x-b‖ ∂μ i := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ε/2 + B.indicator (fun _ ↦ C) x ∂μ i :=
      integral_mono ifb.norm ((integrable_const _).add ((integrable_const _).indicator bm)) bound
    _ = ε/2+C*(μ i).real B := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator bm),integral_const,
        measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_indicator bm,integral_const]
      simp [measureReal_def,mul_comm]
    _ < ε := by
      have hc := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp (show (μ i).real B < ε/(2*C) from hi)
      nlinarith only [hc]

theorem local_kernel_averages_of_tail_and_small_set_control {I X : Type*}
    [MeasurableSpace X] {l : Filter I} (μ : I → Measure X)
    (pm : ∀ i, IsProbabilityMeasure (μ i)) (σ : Measure X)
    (Q : ℝ → I → Set X) {f : X → ℝ} (mf : Measurable f)
    {b M : ℝ} (bf : ∀ x, ‖f x-b‖ ≤ M)
    (tail : ∀ γ > 0, ∃ A > 0, ∀ᶠ i in l, (μ i).real (Q A i)ᶜ < γ)
    (loc : ∀ A > 0, ∀ γ > 0, ∃ τ > 0, ∀ᶠ i in l,
      ∀ J, MeasurableSet J → J ⊆ Q A i → σ.real J / σ.real (Q A i) < τ → (μ i).real J < γ)
    (mq : ∀ A i, MeasurableSet (Q A i))
    (density : ∀ A > 0, ∀ t > 0, Tendsto
      (fun i ↦ σ.real ({x | t ≤ ‖f x-b‖} ∩ Q A i) / σ.real (Q A i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 b) := by
  apply varying_probability_integral_of_small_deviations μ pm mf bf
  intro t t0
  rw [Metric.tendsto_nhds]
  intro ε e0
  obtain ⟨A,A0,te⟩ := tail (ε/2) (by positivity)
  obtain ⟨τ,τ0,loc⟩ := loc A A0 (ε/2) (by positivity)
  have de := (density A A0 t t0).eventually (Iio_mem_nhds τ0)
  filter_upwards [te,loc,de] with i ht hl hd
  letI := pm i
  let B := {x | t ≤ ‖f x-b‖}
  have bm : MeasurableSet B := measurableSet_le measurable_const (mf.sub measurable_const).norm
  have inside := hl (B ∩ Q A i) (bm.inter (mq A i)) inter_subset_right hd
  have se : B ⊆ (B ∩ Q A i) ∪ (Q A i)ᶜ := by
    intro x hx
    by_cases h : x ∈ Q A i
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr h
  have v := (measureReal_mono (μ:=μ i) se).trans (measureReal_union_le (μ:=μ i) _ _)
  change dist ((μ i).real B) 0 < ε
  rw [dist_zero_right,Real.norm_of_nonneg measureReal_nonneg]
  exact v.trans_lt (by linarith [inside,ht])

theorem norm_deviation_density_of_average_tendsto {I X : Type*} [MeasurableSpace X]
    {l : Filter I} (σ : Measure X) [IsFiniteMeasure σ] (Q : I → Set X)
    {f : X → ℝ} (mf : Measurable f) (if' : Integrable f σ) {b : ℝ}
    (h : Tendsto (fun i ↦ ⨍ y in Q i, ‖f y-b‖ ∂σ) l (𝓝 0))
    {t : ℝ} (t0 : 0 < t) :
    Tendsto (fun i ↦ σ.real ({x | t ≤ ‖f x-b‖} ∩ Q i) / σ.real (Q i)) l (𝓝 0) := by
  let B := {x | t ≤ ‖f x-b‖}
  have bm : MeasurableSet B := measurableSet_le measurable_const (mf.sub measurable_const).norm
  have int : Integrable (fun y ↦ ‖f y-b‖) σ := (if'.sub (integrable_const _)).norm
  have le (i : I) : σ.real (B ∩ Q i) / σ.real (Q i) ≤ (⨍ y in Q i, ‖f y-b‖ ∂σ)/t := by
    have H := mul_meas_ge_le_integral_of_nonneg (μ:=σ.restrict (Q i))
      (ae_of_all _ (fun y ↦ norm_nonneg (f y-b))) int.integrableOn t
    change t * (σ.restrict (Q i)).real B ≤ _ at H
    rw [measureReal_restrict_apply bm] at H
    rw [setAverage_eq,smul_eq_mul,le_div_iff₀ t0]
    have H' := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (measureReal_nonneg (μ:=σ) (s:=Q i)))
    convert H' using 1
    simp only [div_eq_mul_inv]
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_div] using h.div_const t)
    (Eventually.of_forall (fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg))
    (Eventually.of_forall le)

#print axioms varying_probability_integral_of_small_deviations
#print axioms local_kernel_averages_of_tail_and_small_set_control
#print axioms norm_deviation_density_of_average_tendsto
end
end WassersteinHarmonicMapUniqueness
