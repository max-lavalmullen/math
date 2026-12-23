import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Cauchy

/-! A compact target turns convergent moments on a uniformly dense
family into a probability endpoint. Riesz representation constructs
the limit law, rather than assuming compactness of the space of laws. -/
open MeasureTheory Set Filter CompactlySupported CompactlySupportedContinuousMap
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1400000
variable {K I : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem probability_integral_dist_le_norm (μ : ProbabilityMeasure K) (f g : C(K,ℝ)) :
    dist (∫ z,f z ∂(μ : Measure K)) (∫ z,g z ∂(μ : Measure K)) ≤ ‖f-g‖ := by
  have int (h : C(K,ℝ)) : Integrable h (μ : Measure K) :=
    (BoundedContinuousFunction.mkOfCompact h).integrable _
  rw [dist_eq_norm, ← integral_sub (int f) (int g)]
  simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=(μ : Measure K))
      (ae_of_all _ (fun z ↦ ContinuousMap.norm_coe_le_norm (f-g) z)))

theorem compact_probability_all_moment_limits_of_dense
    {F : Filter I} [NeBot F] (μ : I → ProbabilityMeasure K)
    {S : Set C(K,ℝ)} (dense : Dense S)
    (limits : ∀ f ∈ S, ∃ a : ℝ, Tendsto (fun i ↦ ∫ z, f z ∂(μ i : Measure K)) F (𝓝 a))
    (f : C(K,ℝ)) :
    ∃ a : ℝ, Tendsto (fun i ↦ ∫ z,f z ∂(μ i : Measure K)) F (𝓝 a) := by
  let M (g : C(K,ℝ)) (i : I) := ∫ z,g z ∂(μ i : Measure K)
  change ∃ a : ℝ, Tendsto (M f) F (𝓝 a)
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε ep
  obtain ⟨g,gs,dg⟩ := Metric.mem_closure_iff.mp (dense f) (ε/5) (by positivity)
  obtain ⟨a,ha⟩ := limits g gs
  let A := {i | dist (M g i) a < ε/5}
  have ev : A ∈ F := Metric.tendsto_nhds.mp ha _ (by positivity)
  refine ⟨M f '' A,?_,?_⟩
  · change (M f) ⁻¹' (M f '' A) ∈ F
    exact mem_of_superset ev (fun i hi ↦ mem_image_of_mem _ hi)
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    have d₁ : dist (M f i) (M g i) ≤ dist f g := by
      rw [dist_eq_norm f g]
      exact probability_integral_dist_le_norm (μ i) f g
    have d₂ : dist (M g j) (M f j) ≤ dist f g := by
      rw [dist_comm f g,dist_eq_norm g f]
      exact probability_integral_dist_le_norm (μ j) g f
    have h₁ : dist (M g i) a < ε/5 := hi
    have h₂ : dist a (M g j) < ε/5 := by rw [dist_comm]; exact hj
    linarith only [ep,d₁,d₂,dg,h₁,h₂,
      dist_triangle (M f i) (M g i) (M f j),
      dist_triangle (M g i) a (M f j),
      dist_triangle a (M g j) (M f j)]

theorem compact_probability_weak_endpoint_of_dense_moments
    {F : Filter I} [NeBot F] (μ : I → ProbabilityMeasure K)
    {S : Set C(K,ℝ)} (dense : Dense S)
    (limits : ∀ f ∈ S, ∃ a : ℝ, Tendsto (fun i ↦ ∫ z, f z ∂(μ i : Measure K)) F (𝓝 a)) :
    ∃ a : ProbabilityMeasure K, Tendsto μ F (𝓝 a) := by
  classical
  let M (f : C_c(K,ℝ)) (i : I) := ∫ z,f z ∂(μ i : Measure K)
  have h (f : C_c(K,ℝ)) : ∃ a, Tendsto (M f) F (𝓝 a) :=
    compact_probability_all_moment_limits_of_dense μ dense limits f.toContinuousMap
  choose m hm using h
  have int (f : C_c(K,ℝ)) (i : I) : Integrable f (μ i : Measure K) :=
    (BoundedContinuousFunction.mkOfCompact f.toContinuousMap).integrable _
  let Λ : C_c(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := m
      map_add' := fun f g ↦ tendsto_nhds_unique (hm (f+g)) (by
        convert (hm f).add (hm g) using 1
        funext i
        exact integral_add (int f i) (int g i))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm (c • f)) (by
        convert (hm f).const_mul c using 1
        funext i
        exact integral_const_mul c (⇑f)) }
  have pos (f : C_c(K,ℝ)) (hf : 0 ≤ f) : 0 ≤ Λ f :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hm f)
      (Eventually.of_forall fun i ↦ integral_nonneg (show ∀ x, 0 ≤ f x from fun x ↦ hf x))
  let one : C_c(K,ℝ) := ContinuousMap.liftCompactlySupported (1 : C(K,ℝ))
  have oneVal (x : K) : one x = 1 := rfl
  have oneLim : Λ one = 1 := tendsto_nhds_unique (hm one) (by
    have e (i : I) : M one i = 1 := by simp [M,oneVal,integral_const,measureReal_def]
    rw [show M one = (fun _ : I ↦ (1:ℝ)) from funext e]
    exact tendsto_const_nhds)
  let a := RealRMK.rieszMeasure pos
  have e₁ : a univ ≤ 1 := by
    have z := RealRMK.rieszMeasure_le_of_eq_one pos (f:=one)
      (fun x ↦ by rw [oneVal]; norm_num) isCompact_univ (fun x _ ↦ oneVal x)
    simpa only [oneLim,ENNReal.ofReal_one] using z
  have i₁ := RealRMK.integral_rieszMeasure pos one
  have e₂ : a.real univ = 1 := by
    change (∫ x, one x ∂a) = Λ one at i₁
    simpa only [oneVal,integral_const,smul_eq_mul,mul_one,oneLim] using i₁
  have aProb : IsProbabilityMeasure a := ⟨by
    rw [← ENNReal.ofReal_toReal (ne_of_lt (e₁.trans_lt ENNReal.one_lt_top))]
    simpa only [measureReal_def,ENNReal.ofReal_one] using congrArg ENNReal.ofReal e₂⟩
  refine ⟨⟨a,aProb⟩,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  intro g
  let f : C_c(K,ℝ) := ContinuousMap.liftCompactlySupported g.toContinuousMap
  have e : (∫ x, g x ∂a) = m f := RealRMK.integral_rieszMeasure pos f
  change Tendsto (M f) F (𝓝 (∫ x, g x ∂a))
  rw [e]
  exact hm f

#print axioms probability_integral_dist_le_norm
#print axioms compact_probability_all_moment_limits_of_dense
#print axioms compact_probability_weak_endpoint_of_dense_moments
end
end WassersteinHarmonicMapUniqueness
