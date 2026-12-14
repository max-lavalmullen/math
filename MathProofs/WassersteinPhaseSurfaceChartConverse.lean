import MathProofs.WassersteinVariablePhysicalSobolev
import MathProofs.WassersteinMovingObservableTrace
import MathProofs.WassersteinBilipZeroTraceEnergy
import MathProofs.WassersteinBilipTransportBoundary
import MathProofs.WassersteinSmoothTraceAlgebra

/-! The converse for metric traces equal surface-almost everywhere.
Test every full source-dependent phase observable directly: after
physical zero extension, a plateau test cancels the entire phase
boundary integral. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1850000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "Z" => (Fin d → ℝ)
local notation "T" => (phaseCoordinatesToEuclidean (d+1))
local notation "ℒ" => (volume : Measure E)

theorem phase_ae_surface_metric_trace_implies_boundary {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (nΩ : Ωᶜ.Nonempty)
    (charts : HasRigidLipschitzBoundaryCharts Ω)
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (hw : AdmissibleVelocity (T ⁻¹' Ω) η w)
    {a b : E → ProbabilityMeasure Y}
    (ta : MetricTraceOnBilipPlaques Ω κ a) (tb : MetricTraceOnBilipPlaques Ω η b)
    (eq : a =ᵐ[(μH[(d:ℝ)] : Measure E).restrict (frontier Ω)] b)
    {δ : ℕ → ℝ} (dp : ∀ n, 0 < δ n) (da : Antitone δ) (dL : Tendsto δ atTop (𝓝 0)) :
    PhaseSameBoundaryFunctional (T ⁻¹' Ω) κ η v w := by
  intro i A as ac
  let U := T ⁻¹' Ω
  let f := (U.indicator (phaseVariableMoment κ A-phaseVariableMoment η A)) ∘ (T).symm
  let N (j : Fin (d+1)) := U.indicator (phaseVariableDerivative κ v j A-phaseVariableDerivative η w j A)
  let G (x : E) := T (fun j ↦ N j ((T).symm x))
  obtain ⟨mf,mg,weak⟩ := phase_variableObservable_difference_physical_local_weakL2 oΩ bΩ hv hw as ac
  have ww : ∀ e : E, weakDirectionalDerivative ℒ Ω e f (directionGrad G e) := weak
  have zero : ZeroObservableApproachOnBilipPlaques Ω f := by
    intro p proj out
    let ap (x : Z) := (a (p.A (x,p.g x)) : Measure Y)
    have pa (x : Z) : IsProbabilityMeasure (ap x) := by infer_instance
    have e := surface_ae_eq_on_bilip_plaque p proj out eq
    have ht : PhaseChartTransportTrace volume p.B p.T p.A p.g η ap := by
      filter_upwards [tb p proj out,e] with x ⟨β,pβ,eβ,lβ⟩ hx
      refine ⟨β,pβ,eβ,?_⟩
      dsimp [ap]
      rw [hx]
      exact lβ
    have H := phase_equal_chart_endpoints_zero_variable_approach p.line pa (ta p proj out) ht
      as.continuous ac
    filter_upwards [H,ae_restrict_mem (μ:=(volume : Measure Z)) p.mB] with x ⟨u,eq,lim⟩ hx
    refine ⟨u,?_ ,lim⟩
    filter_upwards [eq,ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc]
      with t ht ti
    have hin : (T).symm (p.A (x,t+p.g x)) ∈ U := by
      change T ((T).symm (p.A (x,t+p.g x))) ∈ Ω
      simpa only [(T).apply_symm_apply] using p.inside x hx t ti
    change u t = U.indicator (phaseVariableMoment κ A-phaseVariableMoment η A)
      ((T).symm (p.A (x,t+p.g x)))
    rw [indicator_of_mem hin]
    exact ht
  let e : E := T (Pi.single i 1)
  have W := bilip_zero_representatives_global_weak_zero_extension oΩ bΩ nΩ charts mf mg ww zero dp da dL e
  obtain ⟨χ,cs,cc,c1⟩ := compact_set_ambient_cutoff bΩ.isCompact_closure
  have J := W χ cs cc (subset_univ _)
  have c (x : E) (hx : x ∈ Ω) : χ x = 1 := c1 x (subset_closure hx)
  have cd (x : E) (hx : x ∈ Ω) : fderiv ℝ χ x = 0 := by
    have H : χ =ᶠ[𝓝 x] (fun _ ↦ (1:ℝ)) := by
      filter_upwards [oΩ.mem_nhds hx] with y hy
      exact c y hy
    rw [H.fderiv_eq]
    have Wc : fderiv ℝ (fun _ : E ↦ (1:ℝ)) = 0 := fderiv_fun_const _
    exact congrFun Wc x
  have z : (∫ x, Ω.indicator f x * fderiv ℝ χ x e ∂ℒ) = 0 := by
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun x ↦ ?_
    change Ω.indicator f x * fderiv ℝ χ x e = 0
    by_cases hx : x ∈ Ω
    · rw [cd x hx,ContinuousLinearMap.zero_apply,mul_zero]
    · rw [indicator_of_notMem hx,zero_mul]
  let Φ (x : E) := phaseVariableDerivative κ v i A ((T).symm x) -
    phaseVariableDerivative η w i A ((T).symm x)
  have eg (x : E) (hx : x ∈ Ω) : directionGrad G e x = Φ x := by
    have ee : e = EuclideanSpace.single i (1:ℝ) := by
      ext j
      rfl
    have hu : (T).symm x ∈ U := by
      change T ((T).symm x) ∈ Ω
      rwa [(T).apply_symm_apply]
    rw [directionGrad,ee,EuclideanSpace.inner_single_right]
    change ((1:ℝ) * N i ((T).symm x)) = Φ x
    rw [one_mul]
    change U.indicator (phaseVariableDerivative κ v i A-phaseVariableDerivative η w i A)
      ((T).symm x) = Φ x
    rw [indicator_of_mem hu]
    rfl
  have JJ : (∫ x, Ω.indicator (directionGrad G e) x * χ x ∂ℒ) = ∫ x in Ω, Φ x ∂ℒ := by
    rw [← integral_indicator oΩ.measurableSet]
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    change Ω.indicator (directionGrad G e) x * χ x = Ω.indicator Φ x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx,indicator_of_mem hx,c x hx,mul_one,eg x hx]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  change (∫ x, Ω.indicator f x * fderiv ℝ χ x e ∂ℒ) =
    -(∫ x, Ω.indicator (directionGrad G e) x * χ x ∂ℒ) at J
  rw [z,JJ] at J
  have zeroΦ : (∫ x in Ω, Φ x ∂ℒ) = 0 := by linarith only [J]
  have mp := phase_coordinate_measurePreserving (d:=d+1)
  have rp : MeasurePreserving T ((volume : Measure X).restrict U) ((ℒ).restrict Ω) :=
    ⟨mp.measurable,by rw [← Measure.restrict_map mp.measurable oΩ.measurableSet,mp.map_eq]⟩
  have eq := rp.integral_comp (T).toHomeomorph.measurableEmbedding Φ
  have zU : (∫ x in U, phaseVariableDerivative κ v i A x-phaseVariableDerivative η w i A x) = 0 := by
    rw [zeroΦ] at eq
    simpa only [Φ,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,eq_comm] using eq
  have bu : Bornology.IsBounded U := by
    have eqU : U = (T).symm '' Ω := by
      ext x
      constructor
      · intro hx
        exact ⟨T x,hx,(T).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change T ((T).symm y) ∈ Ω
        simpa only [(T).apply_symm_apply] using hy
    rw [eqU]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  have hU : volume U < ⊤ := bu.measure_lt_top
  haveI : IsFiniteMeasure ((volume : Measure X).restrict U) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have a1 : ContDiff ℝ 1 A := as.of_le (by simp)
  have mκ := (phase_variableDerivative_memLp hU hv i a1 ac).integrable (by norm_num)
  have mη := (phase_variableDerivative_memLp hU hw i a1 ac).integrable (by norm_num)
  rw [integral_sub mκ mη,sub_eq_zero] at zU
  rw [phase_boundaryFunctional_eq_integral_variableDerivative hU hv i a1 ac,
    phase_boundaryFunctional_eq_integral_variableDerivative hU hw i a1 ac]
  exact zU

theorem phase_surface_ae_metric_trace_implies_weak_boundary {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω)
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (hw : AdmissibleVelocity (T ⁻¹' Ω) η w)
    {a b : E → ProbabilityMeasure Y}
    (ta : MetricTraceOnBilipPlaques Ω κ a) (tb : MetricTraceOnBilipPlaques Ω η b)
    (eq : a =ᵐ[(μH[(d:ℝ)] : Measure E).restrict (frontier Ω)] b) :
    PhaseSameBoundaryFunctional (T ⁻¹' Ω) κ η v w := by
  have nΩ : Ωᶜ.Nonempty := by
    by_contra hn
    have hu : Ω = univ := by
      have h := not_nonempty_iff_eq_empty.mp hn
      simpa only [compl_compl,compl_empty] using congrArg compl h
    exact (NormedSpace.unbounded_univ ℝ E) (hu ▸ bΩ)
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have dp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have da : Antitone δ := by
    intro m n h
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have dL : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact phase_ae_surface_metric_trace_implies_boundary oΩ bΩ nΩ charts hv hw ta tb eq dp da dL

#print axioms phase_ae_surface_metric_trace_implies_boundary
#print axioms phase_surface_ae_metric_trace_implies_weak_boundary
end
end WassersteinHarmonicMapUniqueness
