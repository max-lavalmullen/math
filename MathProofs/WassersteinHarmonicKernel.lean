import MathProofs.WassersteinDirichletBoundaryFunctional
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Defs

/-! Weak continuity and Borel kernel property of actual harmonic measures. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem smooth_dirichlet_trace_exists {Ω : Set E} (oΩ : IsOpen Ω) {R : ℝ}
    (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    {r : C(frontier Ω,ℝ)} {K : IsCompact (frontier Ω)}
    (hr : r ∈ smoothTraceAlgebra (frontier Ω) K) :
    ∃ v, SmoothDirichletTrace Ω r v := by
  obtain ⟨f,fs,fc,fr⟩ := hr
  let u := smoothAmbientGraph fs fc
  obtain ⟨c,hc,_⟩ := euclidean_harmonic_correction hR sub hd u.val.2
  have cc : AmbientHarmonicCorrection u c := fun b ↦ by simpa only [L2.inner_def] using hc b
  obtain ⟨v,vh,ve,_⟩ := ambient_harmonic_correction_classical oΩ cc
  exact ⟨v,f,fs,fc,c,fr,cc,vh,ve⟩

section Integral
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

theorem probability_integral_continuous_map_dist_le (μ : ProbabilityMeasure X)
    (f g : C(X,ℝ)) :
    dist (∫ z, f z ∂(μ : Measure X)) (∫ z, g z ∂(μ : Measure X)) ≤ dist f g := by
  have I (k : C(X,ℝ)) : Integrable (⇑k) (μ : Measure X) :=
    k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (I f) (I g), dist_eq_norm]
  have B := norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
    (f := fun z ↦ f z - g z) (C := ‖f-g‖)
  simpa [measureReal_def] using B (ae_of_all _ (fun z ↦ (f-g).norm_coe_le_norm z))

theorem probability_integral_continuous_map_lipschitz (μ : ProbabilityMeasure X) :
    LipschitzWith 1 (fun f : C(X,ℝ) ↦ ∫ z, f z ∂(μ : Measure X)) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa using probability_integral_continuous_map_dist_le μ f g

theorem probability_measure_eq_of_dense_tests [BorelSpace X] [HasOuterApproxClosed X]
    (μ ν : ProbabilityMeasure X) (D : Set C(X,ℝ)) (hd : Dense D)
    (h : ∀ f ∈ D, (∫ z, f z ∂(μ : Measure X)) = ∫ z, f z ∂(ν : Measure X)) : μ = ν := by
  apply Subtype.ext
  show (μ : Measure X) = (ν : Measure X)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ z, f.toContinuousMap z ∂(μ : Measure X)) = ∫ z, f.toContinuousMap z ∂(ν : Measure X)
  have den : DenseRange ((↑) : D → C(X,ℝ)) := by
    rw [DenseRange,Subtype.range_coe]
    exact hd
  apply isClosed_property (p := fun g : C(X,ℝ) ↦
    (∫ z, g z ∂(μ : Measure X)) = ∫ z, g z ∂(ν : Measure X)) den
  · exact isClosed_eq (probability_integral_continuous_map_lipschitz μ).continuous
      (probability_integral_continuous_map_lipschitz ν).continuous
  · exact fun a ↦ h a a.property

theorem continuous_probability_from_dense_tests {A : Type*} [TopologicalSpace A]
    (μ : A → ProbabilityMeasure X) (D : Set C(X,ℝ)) (hd : Dense D)
    (h : ∀ f ∈ D, Continuous (fun x ↦ ∫ z, f z ∂(μ x : Measure X))) : Continuous μ := by
  have all (f : C(X,ℝ)) : Continuous (fun x ↦ ∫ z, f z ∂(μ x : Measure X)) := by
    obtain ⟨g,hg,lim⟩ := mem_closure_iff_seq_limit.mp (hd f)
    apply TendstoUniformly.continuous (p := atTop) (f := fun x ↦ ∫ z, f z ∂(μ x : Measure X))
      (F := fun n x ↦ ∫ z, g n z ∂(μ x : Measure X))
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp lim) ε hε] with n hn x
      rw [dist_comm]
      exact (probability_integral_continuous_map_dist_le (μ x) _ _).trans_lt hn
    · exact Eventually.of_forall (fun n ↦ h _ (hg n))
  rw [continuous_iff_continuousAt]
  intro x
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    (fun f ↦ (all f.toContinuousMap).continuousAt.tendsto)
end Integral

section Kernel
variable {A X : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
  [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem continuous_probability_measurable_apply {μ : A → ProbabilityMeasure X} (h : Continuous μ)
    {s : Set X} (hs : MeasurableSet s) : Measurable (fun x ↦ (μ x : Measure X) s) := by
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ Measurable (fun x ↦ (μ x : Measure X) s))
    BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ s hs
  · simpa only [measure_empty] using (measurable_const (a := (0 : ℝ≥0∞)))
  · intro t ht
    apply LowerSemicontinuous.measurable
    rw [lowerSemicontinuous_iff_le_liminf]
    intro x
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (h.continuousAt.tendsto : Tendsto μ (𝓝 x) (𝓝 (μ x))) (show IsOpen t from ht)
  · intro t ht ih
    have H (x : A) : (μ x : Measure X) tᶜ = 1 - (μ x : Measure X) t := by
      rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    simpa only [H] using measurable_const.sub ih
  · intro f hd hm ih
    have H (x : A) : (μ x : Measure X) (⋃ i, f i) = ∑' i, (μ x : Measure X) (f i) :=
      measure_iUnion hd hm
    simp only [H, ENNReal.tsum_eq_iSup_sum]
    exact Measurable.iSup (fun t ↦ Finset.measurable_sum t (fun i _ ↦ ih i))

def continuousProbabilityKernel {μ : A → ProbabilityMeasure X} (h : Continuous μ) :
    ProbabilityTheory.Kernel A X :=
  ⟨fun x ↦ (μ x : Measure X), Measure.measurable_of_measurable_coe _
    (fun _ hs ↦ continuous_probability_measurable_apply h hs)⟩

instance continuousProbabilityKernel_isMarkov {μ : A → ProbabilityMeasure X} (h : Continuous μ) :
    ProbabilityTheory.IsMarkovKernel (continuousProbabilityKernel h) :=
  ⟨fun x ↦ (μ x).property⟩
end Kernel

theorem source_boundary_harmonic_weakly_continuous {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    (μ : Ω → ProbabilityMeasure (frontier Ω))
    (rep : ∀ (x : Ω) (r : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω r v →
        (∫ z, r z ∂(μ x : Measure (frontier Ω))) = v x) : Continuous μ := by
  have K : IsCompact (frontier Ω) := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans (closure_minimal sub Metric.isClosed_closedBall))
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp K
  apply continuous_probability_from_dense_tests μ _ (smooth_trace_algebra_dense K)
  intro f hf
  obtain ⟨v,V⟩ := smooth_dirichlet_trace_exists oΩ hR sub hd hf
  have eq : (fun x : Ω ↦ ∫ z, f z ∂(μ x : Measure (frontier Ω))) = fun x : Ω ↦ v x :=
    funext (fun x ↦ rep x f v V)
  rw [eq]
  obtain ⟨_,_,_,_,_,_,hv,_⟩ := V
  exact continuousOn_iff_continuous_restrict.mp
    (fun x hx ↦ (hv x hx).1.continuousAt.continuousWithinAt)

theorem source_boundary_harmonic_probability_unique {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d) (x : Ω)
    (μ ν : ProbabilityMeasure (frontier Ω))
    (repμ : ∀ (r : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω r v →
        (∫ z, r z ∂(μ : Measure (frontier Ω))) = v x)
    (repν : ∀ (r : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω r v →
        (∫ z, r z ∂(ν : Measure (frontier Ω))) = v x) : μ = ν := by
  have K : IsCompact (frontier Ω) := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans (closure_minimal sub Metric.isClosed_closedBall))
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp K
  apply probability_measure_eq_of_dense_tests μ ν _ (smooth_trace_algebra_dense K)
  intro r hr
  obtain ⟨v,V⟩ := smooth_dirichlet_trace_exists oΩ hR sub hd hr
  rw [repμ r v V, repν r v V]

theorem source_boundary_harmonic_kernel {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d) :
    ∃ (μ : Ω → ProbabilityMeasure (frontier Ω)) (κ : ProbabilityTheory.Kernel Ω (frontier Ω)),
      Continuous μ ∧ ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ x, κ x = (μ x : Measure (frontier Ω))) ∧
      ∀ (x : Ω) (r : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω r v →
        (∫ z, r z ∂κ x) = v x := by
  choose ν νprop νrep using fun x : Ω ↦ source_boundary_harmonic_probability oΩ hR sub hd x
  let μ (x : Ω) : ProbabilityMeasure (frontier Ω) := ⟨ν x,νprop x⟩
  have C : Continuous μ := source_boundary_harmonic_weakly_continuous oΩ hR sub hd μ νrep
  exact ⟨μ,continuousProbabilityKernel C,C,inferInstance,fun _ ↦ rfl,νrep⟩

#print axioms smooth_dirichlet_trace_exists
#print axioms probability_integral_continuous_map_dist_le
#print axioms probability_measure_eq_of_dense_tests
#print axioms continuous_probability_from_dense_tests
#print axioms continuous_probability_measurable_apply
#print axioms continuousProbabilityKernel
#print axioms source_boundary_harmonic_weakly_continuous
#print axioms source_boundary_harmonic_probability_unique
#print axioms source_boundary_harmonic_kernel
end
end WassersteinHarmonicMapUniqueness
