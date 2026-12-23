import MathProofs.WassersteinCouplingMixture
import MathProofs.WassersteinGlobalTransportTraceOnBilipPlaques
import MathProofs.WassersteinPhaseSurfaceChartConverse

/-! The original weak boundary functional and the actual metric
trace agree as equivalence relations for compact finite-action
kernels on bounded rigid Lipschitz source domains. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1250000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))

theorem finite_action_metric_trace_boundary_equivalence {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (hw : AdmissibleVelocity (T ⁻¹' Ω) η w)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (cκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0)
    (cη : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), η x Kᶜ = 0) :
    ∃ a b : E → ProbabilityMeasure K,
      @Measurable E (ProbabilityMeasure K) _ (borel (ProbabilityMeasure K)) a ∧
      @Measurable E (ProbabilityMeasure K) _ (borel (ProbabilityMeasure K)) b ∧
      let A (x : E) := (a x).map (measurable_subtype_coe : Measurable (Subtype.val : K → Y)).aemeasurable
      let B (x : E) := (b x).map (measurable_subtype_coe : Measurable (Subtype.val : K → Y)).aemeasurable
      MetricTraceOnBilipPlaques Ω κ A ∧ MetricTraceOnBilipPlaques Ω η B ∧
      (PhaseSameBoundaryFunctional (T ⁻¹' Ω) κ η v w ↔
        A =ᵐ[(μH[(d:ℝ)] : Measure E).restrict (frontier Ω)] B) := by
  obtain ⟨a,ma,ta⟩ := finite_action_global_transport_trace_on_bilip_plaques oΩ bΩ ch hv hK neK cκ
  obtain ⟨b,mb,tb⟩ := finite_action_global_transport_trace_on_bilip_plaques oΩ bΩ ch hw hK neK cη
  refine ⟨a,b,ma,mb,ta,tb,?_⟩
  exact ⟨fun eq ↦ phase_boundary_implies_bilip_surface_transport_eq oΩ bΩ ch hv hw eq hK cκ cη ta tb,
    phase_surface_ae_metric_trace_implies_weak_boundary oΩ bΩ ch hv hw ta tb⟩

theorem finite_action_metric_trace_vector_boundary_equivalence {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (hw : AdmissibleVelocity (T ⁻¹' Ω) η w)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (cκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0)
    (cη : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), η x Kᶜ = 0) :
    ∃ a b : E → ProbabilityMeasure K,
      @Measurable E (ProbabilityMeasure K) _ (borel (ProbabilityMeasure K)) a ∧
      @Measurable E (ProbabilityMeasure K) _ (borel (ProbabilityMeasure K)) b ∧
      let A (x : E) := (a x).map (measurable_subtype_coe : Measurable (Subtype.val : K → Y)).aemeasurable
      let B (x : E) := (b x).map (measurable_subtype_coe : Measurable (Subtype.val : K → Y)).aemeasurable
      MetricTraceOnBilipPlaques Ω κ A ∧ MetricTraceOnBilipPlaques Ω η B ∧
      ((∀ Φ : P → X, ContDiff ℝ 1 Φ →
        phaseVectorBoundaryFunctional (T ⁻¹' Ω) κ v Φ =
          phaseVectorBoundaryFunctional (T ⁻¹' Ω) η w Φ) ↔
        A =ᵐ[(μH[(d:ℝ)] : Measure E).restrict (frontier Ω)] B) := by
  obtain ⟨a,b,ma,mb,ta,tb,e⟩ :=
    finite_action_metric_trace_boundary_equivalence oΩ bΩ ch hv hw hK neK cκ cη
  refine ⟨a,b,ma,mb,ta,tb,?_⟩
  let U := T ⁻¹' Ω
  have mU : MeasurableSet U := oΩ.measurableSet.preimage (T).continuous.measurable
  have bU : Bornology.IsBounded U := by
    have Q : U = (T).symm '' Ω := by
      ext x
      constructor
      · intro hx
        exact ⟨T x,hx,(T).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change T ((T).symm y) ∈ Ω
        simpa only [(T).apply_symm_apply] using hy
    rw [Q]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  exact (phase_sameBoundaryFunctional_iff_vector_c1 hv hw mU bU hK cκ cη).symm.trans e

theorem bilip_metric_trace_of_equal_kernel {Ω : Set E}
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {a : E → ProbabilityMeasure Y}
    (tκ : MetricTraceOnBilipPlaques Ω κ a) (tη : MetricTraceOnBilipPlaques Ω η a) :
    MetricTraceOnBilipPlaques Ω (equalKernel κ η) a := by
  intro p hp out
  filter_upwards [tκ p hp out,tη p hp out] with x ⟨α,pα,eα,lα⟩ ⟨β,pβ,eβ,lβ⟩
  letI : ∀ t, IsProbabilityMeasure (α t) := pα
  letI : ∀ t, IsProbabilityMeasure (β t) := pβ
  refine ⟨(fun t ↦ equalMixture (α t) (β t)),fun t ↦ inferInstance,?_,
    wassersteinSquared_equalMixture_common_trace α β (a (p.A (x,p.g x))) lα lβ⟩
  filter_upwards [eα,eβ] with t hα hβ
  rw [equalKernel_apply,hα,hβ]

theorem bilip_metric_trace_preserved_by_compact_interior_change {Ω : Set E}
    (oΩ : IsOpen Ω) {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {a : E → ProbabilityMeasure Y} (ta : MetricTraceOnBilipPlaques Ω κ a)
    {C : Set X} (cC : IsCompact C) (sC : C ⊆ T ⁻¹' Ω)
    (eq : ∀ x ∉ C, η x = κ x) :
    MetricTraceOnBilipPlaques Ω η a := by
  classical
  intro p hp out
  filter_upwards [ta p hp out,ae_restrict_mem (μ:=(volume : Measure (Fin d → ℝ))) p.mB]
    with x ⟨α,pα,eα,lα⟩ xB
  let u (t : ℝ) := (T).symm (p.A (x,t+p.g x))
  have uc : Continuous u := by
    have L : u = (fun t : ℝ ↦ (T).symm (p.A (x,0)+(t+p.g x) • p.e)) :=
      funext (fun t ↦ congrArg (T).symm (p.line x (t+p.g x)))
    rw [L]
    exact (T).symm.continuous.comp (by fun_prop)
  have out₀ : u 0 ∉ C := by
    intro hC
    have ho := sC hC
    change T ((T).symm (p.A (x,0+p.g x))) ∈ Ω at ho
    rw [(T).apply_symm_apply,zero_add] at ho
    have hxfront : p.A (x,p.g x) ∈ frontier Ω :=
      two_sided_boundary_plaque_patch_subset_frontier p out ⟨x,xB,rfl⟩
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr oΩ) hxfront ho
  have ev : ∀ᶠ t in 𝓝[Ioc 0 p.T] (0:ℝ), u t ∉ C :=
    (uc.continuousAt.continuousWithinAt :
      ContinuousWithinAt u (Ioc 0 p.T) 0).tendsto.eventually
      (cC.isClosed.isOpen_compl.mem_nhds out₀)
  let β (t : ℝ) := if u t ∈ C then η (u t) else α t
  refine ⟨β,fun t ↦ ?_,?_,?_⟩
  · by_cases ht : u t ∈ C
    · rw [show β t = η (u t) from if_pos ht]
      infer_instance
    · rw [show β t = α t from if_neg ht]
      exact pα t
  · filter_upwards [eα] with t ht
    change β t = η (u t)
    by_cases tC : u t ∈ C
    · exact if_pos tC
    · rw [show β t = α t from if_neg tC,eq _ tC]
      exact ht
  · apply lα.congr'
    exact ev.mono fun t ht ↦ congrArg (fun m ↦ wassersteinSquared m _) (if_neg ht).symm

#print axioms bilip_metric_trace_preserved_by_compact_interior_change
#print axioms bilip_metric_trace_of_equal_kernel
#print axioms finite_action_metric_trace_vector_boundary_equivalence
#print axioms finite_action_metric_trace_boundary_equivalence
end
end WassersteinHarmonicMapUniqueness
