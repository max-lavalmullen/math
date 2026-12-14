import MathProofs.WassersteinBilipTransportBoundary
import MathProofs.WassersteinMeasurableMomentInverse
import MathProofs.WassersteinFiniteActionChartEndpoints
import MathProofs.WassersteinBilipScalarSurfaceTrace

/-! Use common intrinsic scalar surface moments, not an arbitrary
assignment of chart values, to select one probability law on the
physical boundary that agrees with every bi-Lipschitz plaque. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2200000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Z" => (Fin d → ℝ)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))
local notation "ℒ" => (volume : Measure E)

theorem finite_action_observable_trace_on_bilip_plaques {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    {f : Y → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) :
    ∃ b : E → ℝ, Measurable b ∧ ∀ p : InwardBoundaryPlaque Ω, HasLipschitzFaceProjection p →
      (∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) →
      ∀ᵐ x ∂(volume : Measure Z).restrict p.B, ∃ u : ℝ → ℝ,
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 p.T),
          (∫ y, f y ∂κ ((T).symm (p.A (x,t+p.g x)))) = u t) ∧
        Tendsto u (𝓝[Ioc 0 p.T] 0) (𝓝 (b (p.A (x,p.g x)))) := by
  let U := T ⁻¹' Ω
  let F := U.indicator (fun x ↦ ∫ y, f y ∂κ x)
  obtain ⟨mf,mg,weak⟩ := finite_action_smooth_observable_physical_weakL2 oΩ bΩ hv fs fc
  obtain ⟨M,hM⟩ := fs.continuous.bounded_above_of_compact_support fc
  have M0 := (norm_nonneg (f 0)).trans (hM 0)
  have ab : ∀ᵐ x ∂(ℒ).restrict Ω, ‖(F ∘ (T).symm) x‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ:=ℒ) oΩ.measurableSet] with x hx
    have iu : (T).symm x ∈ U := by
      change T ((T).symm x) ∈ Ω
      simpa only [(T).apply_symm_apply] using hx
    change ‖U.indicator (fun x ↦ ∫ y, f y ∂κ x) ((T).symm x)‖ ≤ M
    rw [indicator_of_mem iu]
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=κ ((T).symm x)) (ae_of_all _ hM)
  obtain ⟨b,mb,bb⟩ := bounded_weak_sobolev_trace_all_bilip_plaques oΩ bΩ ch mf mg weak M0 ab
  refine ⟨b,mb,?_⟩
  intro p hp out
  obtain ⟨j,bj,tr⟩ := bb p hp out
  filter_upwards [tr,bj,ae_restrict_mem (μ:=(volume : Measure Z)) p.mB] with x ⟨u,uc,u0,eq⟩ ex hx
  have uLim : Tendsto u (𝓝[Ioc 0 p.T] 0) (𝓝 (u 0)) :=
    (uc 0 ⟨le_rfl,p.Tpos.le⟩).tendsto.mono_left
      (nhdsWithin_mono _ (fun _ ht ↦ ⟨ht.1.le,ht.2⟩))
  refine ⟨u,?_,?_⟩
  · filter_upwards [eq,ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with t et ht
    have hin : (T).symm (p.A (x,t+p.g x)) ∈ U := by
      change T ((T).symm (p.A (x,t+p.g x))) ∈ Ω
      simpa only [(T).apply_symm_apply] using p.inside x hx t ht
    change U.indicator (fun x ↦ ∫ y, f y ∂κ x) ((T).symm (p.A (x,t+p.g x))) = u t at et
    rwa [indicator_of_mem hin] at et
  · rw [u0,← ex] at uLim
    exact uLim

theorem finite_action_global_transport_trace_on_bilip_plaques {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (cκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0) :
    ∃ a : E → ProbabilityMeasure K,
      @Measurable E (ProbabilityMeasure K) _ (borel (ProbabilityMeasure K)) a ∧
      MetricTraceOnBilipPlaques Ω κ (fun x ↦ (a x).map measurable_subtype_coe.aemeasurable) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨D,ds,dc,dd⟩ := (target_smooth_algebra_dense hK).exists_countable_dense_subset
  letI : Countable D := dc.to_subtype
  have has (r : D) : ∃ f : Y → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ x : K, r.val x = f x := ds r.property
  choose f fs fc fe using has
  choose b mb localB using (fun r ↦ finite_action_observable_trace_on_bilip_plaques oΩ bΩ ch hv (fs r) (fc r))
  let a₀ : ProbabilityMeasure K :=
    ⟨Measure.dirac (⟨neK.choose,neK.choose_spec⟩ : K),Measure.dirac.isProbabilityMeasure⟩
  let Good (z : E) := ∃ a : ProbabilityMeasure K, ∀ r : D, (∫ y,r.val y ∂(a : Measure K)) = b r z
  let a (z : E) := if hz : Good z then hz.choose else a₀
  have em : MeasurableEmbedding (Subtype.val : K → Y) := .subtype_coe hK.measurableSet
  have ma : @Measurable E (ProbabilityMeasure K) _ (borel (ProbabilityMeasure K)) a :=
    borel_probability_of_dense_measurable_moments dc dd b mb a₀
  refine ⟨a,ma,?_⟩
  intro p hp out
  obtain ⟨aP,hP⟩ := finite_action_chart_transport_endpoints oΩ bΩ ch hv hK neK cκ
    p.preserving p.line p.mg p.mB p.Tpos p.inside
  have matchLocal (r : D) : ∀ᵐ x ∂(volume : Measure Z).restrict p.B,
      (∫ y,r.val y ∂(aP x : Measure K)) = b r (p.A (x,p.g x)) := by
    filter_upwards [localB r p hp out,hP] with x ⟨u,eu,lu⟩ ⟨β,pβ,eβ,lβ⟩
    letI : ∀ t, IsProbabilityMeasure (β t) := pβ
    letI : IsProbabilityMeasure ((aP x : Measure K).map Subtype.val) :=
      ((aP x).map em.measurable.aemeasurable).property
    have tL := wassersteinSquared_tendsto_integral_compact β ((aP x : Measure K).map Subtype.val)
      lβ (fs r).continuous (fc r)
    rw [em.integral_map (μ:=(aP x : Measure K)) (f r)] at tL
    simp_rw [fe r]
    apply scalar_inward_limits_eq_of_ae p.Tpos tL lu
    filter_upwards [eu,eβ] with t ht hβ
    rw [hβ,ht]
  have eq : ∀ᵐ x ∂(volume : Measure Z).restrict p.B, a (p.A (x,p.g x)) = aP x := by
    filter_upwards [ae_all_iff.mpr matchLocal] with x h
    let z := p.A (x,p.g x)
    have gz : Good z := ⟨aP x,h⟩
    have eqAt : a z = gz.choose := dif_pos gz
    change a z = aP x
    rw [eqAt]
    apply Subtype.ext
    apply finite_measure_eq_of_dense_tests (gz.choose : Measure K) (aP x : Measure K) D dd
    intro r hr
    exact (gz.choose_spec ⟨r,hr⟩).trans (h ⟨r,hr⟩).symm
  filter_upwards [eq,hP] with x hx ⟨β,pβ,eβ,lβ⟩
  refine ⟨β,pβ,eβ,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,hx]
  exact lβ

#print axioms finite_action_observable_trace_on_bilip_plaques
#print axioms finite_action_global_transport_trace_on_bilip_plaques
end
end WassersteinHarmonicMapUniqueness
