import MathProofs.WassersteinTwoSidedBoundaryAtlas
import MathProofs.WassersteinBoundaryToMetricTrace
import MathProofs.WassersteinVectorBoundaryC1
import MathProofs.WassersteinHausdorffTraceAssembly

/-! Equality of weak boundary functionals implies equality surface-almost
everywhere of existing metric inward traces on bounded Lipschitz sources. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1400000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "Z" => (Fin d → ℝ)
local notation "T" => (phaseCoordinatesToEuclidean (d+1))

def MetricTraceOnRigidPlaques (Ω : Set E) (κ : Kernel X Y)
    (a : E → ProbabilityMeasure Y) : Prop :=
  ∀ p : InwardBoundaryPlaque Ω,
    (∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) →
    PhaseChartTransportTrace volume p.B p.T p.A p.g κ
      (fun x ↦ (a (p.A (x,p.g x)) : Measure Y))

theorem phase_boundary_implies_surface_transportTrace_eq {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω)
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (hw : AdmissibleVelocity (T ⁻¹' Ω) η w)
    (h : PhaseSameBoundaryFunctional (T ⁻¹' Ω) κ η v w)
    {K : Set Y} (hK : IsCompact K)
    (cκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0)
    (cη : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), η x Kᶜ = 0)
    {a b : E → ProbabilityMeasure Y}
    (ta : MetricTraceOnRigidPlaques Ω κ a) (tb : MetricTraceOnRigidPlaques Ω η b) :
    a =ᵐ[(μH[(d:ℝ)] : Measure E).restrict (frontier Ω)] b := by
  classical
  let U := T ⁻¹' Ω
  have mu : MeasurableSet U := oΩ.measurableSet.preimage (T).continuous.measurable
  have bu : Bornology.IsBounded U := by
    have eq : U = (T).symm '' Ω := by
      ext x
      constructor
      · intro hx
        exact ⟨T x,hx,(T).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change T ((T).symm y) ∈ Ω
        simpa only [(T).apply_symm_apply] using hy
    rw [eq]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  obtain ⟨p,S,cover,ext⟩ := finite_two_sided_boundary_plaque_cover oΩ bΩ charts
  have H (j : frontier Ω) : ∀ᵐ x ∂(volume : Measure Z).restrict (p j).B,
      a ((p j).A (x,(p j).g x)) = b ((p j).A (x,(p j).g x)) := by
    let Pj := p j
    let aj (x : Z) := (a (Pj.A (x,Pj.g x)) : Measure Y)
    let bj (x : Z) := (b (Pj.A (x,Pj.g x)) : Measure Y)
    have pa (x : Z) : IsProbabilityMeasure (aj x) := by infer_instance
    have pb (x : Z) : IsProbabilityMeasure (bj x) := by infer_instance
    have in' : ∀ x ∈ Pj.B, ∀ t ∈ Ioc 0 Pj.T, (T).symm (Pj.A (x,t+Pj.g x)) ∈ U := by
      intro x hx t ht
      change T ((T).symm (Pj.A (x,t+Pj.g x))) ∈ Ω
      rw [(T).apply_symm_apply]
      exact Pj.inside x hx t ht
    have ex' : ∀ x ∈ Pj.B, ∀ t ∈ Ioc 0 Pj.T, (T).symm (Pj.A (x,Pj.g x-t)) ∉ U := by
      intro x hx t ht
      change T ((T).symm (Pj.A (x,Pj.g x-t))) ∉ Ω
      rw [(T).apply_symm_apply]
      exact ext j x hx t ht
    have sa := phase_chart_trace_supported mu Pj.preserving Pj.mg Pj.mB Pj.Tpos in'
      hK.isClosed cκ pa (ta Pj (ext j))
    have sb := phase_chart_trace_supported mu Pj.preserving Pj.mg Pj.mB Pj.Tpos in'
      hK.isClosed cη pb (tb Pj (ext j))
    exact (phase_boundary_implies_chart_transportTrace_eq hv hw mu bu h Pj.preserving
      Pj.line Pj.mg Pj.mB Pj.Tpos in' ex' hK pa pb sa sb (ta Pj (ext j)) (tb Pj (ext j))).mono
      (fun _ e ↦ Subtype.ext e)
  let σ := (μH[(d:ℝ)] : Measure E).restrict (frontier Ω)
  have cS : σ.restrict (⋃ j ∈ (S : Set (frontier Ω)), (p j).patch) = σ :=
    restrict_eq_self_of_ae_mem ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hx ↦ cover hx)
  change ∀ᵐ z ∂σ, a z = b z
  rw [← cS]
  apply (ae_restrict_biUnion_finset_iff (fun j ↦ (p j).patch) S _).mpr
  intro j hj
  let f (x : Z) := (p j).A (x,(p j).g x)
  have ac : (μH[(d:ℝ)] : Measure E).restrict ((p j).patch) ≪
      ((volume : Measure Z).restrict (p j).B).map f := by
    have dim : Module.finrank ℝ Z = d := by simp
    simpa only [dim] using hausdorff_plaque_absolutelyContinuous_map (p j).lip (p j).B
  have leM : σ.restrict ((p j).patch) ≤ (μH[(d:ℝ)] : Measure E).restrict ((p j).patch) :=
    Measure.restrict_mono_measure Measure.restrict_le_self _
  have ac' := leM.absolutelyContinuous.trans ac
  let Sg : (Z × ℝ) ≃ᵐ (Z × ℝ) :=
    { toFun := fun z ↦ (z.1,z.2+(p j).g z.1)
      invFun := fun z ↦ (z.1,z.2-(p j).g z.1)
      left_inv := fun z ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun z ↦ Prod.ext rfl (sub_add_cancel _ _)
      measurable_toFun := measurable_fst.prodMk (measurable_snd.add ((p j).mg.comp measurable_fst))
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub ((p j).mg.comp measurable_fst)) }
  have em : MeasurableEmbedding f := by
    convert (p j).A.measurableEmbedding.comp
      (Sg.measurableEmbedding.comp (measurableEmbedding_prod_mk_right (0:ℝ))) using 1
    funext x
    change (p j).A (x,(p j).g x) = (p j).A (x,0+(p j).g x)
    rw [zero_add]
  exact ac'.ae_le (em.ae_map_iff.mpr (H j))

theorem phase_vector_c1_boundary_implies_surface_transportTrace_eq {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω)
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (hw : AdmissibleVelocity (T ⁻¹' Ω) η w)
    {K : Set Y} (hK : IsCompact K)
    (cκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0)
    (cη : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), η x Kᶜ = 0)
    (h : ∀ Φ : P → X, ContDiff ℝ 1 Φ →
      phaseVectorBoundaryFunctional (T ⁻¹' Ω) κ v Φ =
        phaseVectorBoundaryFunctional (T ⁻¹' Ω) η w Φ)
    {a b : E → ProbabilityMeasure Y}
    (ta : MetricTraceOnRigidPlaques Ω κ a) (tb : MetricTraceOnRigidPlaques Ω η b) :
    a =ᵐ[(μH[(d:ℝ)] : Measure E).restrict (frontier Ω)] b := by
  let U := T ⁻¹' Ω
  have mu : MeasurableSet U := oΩ.measurableSet.preimage (T).continuous.measurable
  have bu : Bornology.IsBounded U := by
    have eq : U = (T).symm '' Ω := by
      ext x
      constructor
      · intro hx
        exact ⟨T x,hx,(T).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change T ((T).symm y) ∈ Ω
        simpa only [(T).apply_symm_apply] using hy
    rw [eq]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  exact phase_boundary_implies_surface_transportTrace_eq oΩ bΩ charts hv hw
    ((phase_sameBoundaryFunctional_iff_vector_c1 hv hw mu bu hK cκ cη).mpr h)
    hK cκ cη ta tb

#print axioms phase_boundary_implies_surface_transportTrace_eq
#print axioms phase_vector_c1_boundary_implies_surface_transportTrace_eq
end
end WassersteinHarmonicMapUniqueness
