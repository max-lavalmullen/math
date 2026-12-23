import MathProofs.WassersteinPhaseObservableChart
import MathProofs.WassersteinObservableWeakLimit
import MathProofs.WassersteinCountableSmoothObservables

/-! Equality of ambient phase boundary functionals forces equality of
the existing Wasserstein inward endpoint laws, chart by chart. The
metric endpoint existence is an explicit hypothesis. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1300000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => Phase d q
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))
local notation "T" => (phaseCoordinatesToEuclidean d)

def PhaseChartTransportTrace (μ : Measure Z) (B : Set Z) (s : ℝ)
    (A : Z × ℝ → E) (g : Z → ℝ) (κ : Kernel X Y) (a : Z → Measure Y) : Prop :=
  ∀ᵐ x ∂μ.restrict B,
    ∃ F : ℝ → Measure Y, (∀ t, IsProbabilityMeasure (F t)) ∧
      F =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)]
        (fun t ↦ κ ((T).symm (A (x,t+g x)))) ∧
      Tendsto (fun t ↦ wassersteinSquared (F t) (a x)) (𝓝[Ioc 0 s] 0) (𝓝 0)

theorem phase_boundary_implies_chart_transportTrace_eq {U : Set X}
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (mU : MeasurableSet U) (bU : Bornology.IsBounded U)
    (h : PhaseSameBoundaryFunctional U κ η v w)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s)
    (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, (T).symm (A (x,t+g x)) ∈ U)
    (outside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, (T).symm (A (x,g x-t)) ∉ U)
    {K : Set Y} (hK : IsCompact K)
    {a b : Z → Measure Y} (pa : ∀ x, IsProbabilityMeasure (a x))
    (pb : ∀ x, IsProbabilityMeasure (b x))
    (sa : ∀ᵐ x ∂μ.restrict B, a x Kᶜ = 0) (sb : ∀ᵐ x ∂μ.restrict B, b x Kᶜ = 0)
    (ta : PhaseChartTransportTrace μ B s A g κ a)
    (tb : PhaseChartTransportTrace μ B s A g η b) :
    a =ᵐ[μ.restrict B] b := by
  obtain ⟨F,fc,fh,sep⟩ := compact_target_has_countable_smooth_separating_tests hK
  have H (f : Y → ℝ) (hf : f ∈ F) :
      ∀ᵐ x ∂μ.restrict B, ∃ u : ℝ → ℝ, ContinuousOn u (Ici 0) ∧ u 0 = 0 ∧
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
          (∫ y, f y ∂κ ((T).symm (A (x,t+g x)))) -
          (∫ y, f y ∂η ((T).symm (A (x,t+g x)))) = u t :=
    phase_observable_difference_zero_inward hv hw mU bU h hA line hg hB hs inside outside
      ((fh f hf).1.of_le (by simp)) (fh f hf).2
  have HA := (eventually_countable_ball fc).mpr H
  filter_upwards [ta,tb,sa,sb,HA] with x ⟨α,pα,eα,lα⟩ ⟨β,pβ,eβ,lβ⟩ ak bk ZS
  letI : IsProbabilityMeasure (a x) := pa x
  letI : IsProbabilityMeasure (b x) := pb x
  letI : ∀ t, IsProbabilityMeasure (α t) := pα
  letI : ∀ t, IsProbabilityMeasure (β t) := pβ
  apply sep (a x) (b x) ak bk
  intro f hF
  obtain ⟨u,uc,u0,eu⟩ := ZS f hF
  have al := wassersteinSquared_tendsto_integral_compact α (a x) lα
    (fh f hF).1.continuous (fh f hF).2
  have bl := wassersteinSquared_tendsto_integral_compact β (b x) lβ
    (fh f hF).1.continuous (fh f hF).2
  have ul : Tendsto u (𝓝[Ioc 0 s] 0) (𝓝 0) := by
    have subI : Ioc (0:ℝ) s ⊆ Ici 0 := fun _ ht ↦ ht.1.le
    have L : Tendsto u (𝓝[Ioc 0 s] 0) (𝓝 (u 0)) := ((uc 0 (by simp)).mono subI).tendsto
    simpa only [u0] using L
  have eu' : (fun t ↦ (∫ y, f y ∂α t) - ∫ y, f y ∂β t)
      =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] u := by
    filter_upwards [eα,eβ,eu] with t ea eb et
    change (∫ y, f y ∂α t) - (∫ y, f y ∂β t) = u t
    rw [ea,eb]
    exact et
  exact sub_eq_zero.mp (scalar_inward_limits_eq_of_ae hs (al.sub bl) ul eu')

theorem phase_chart_trace_supported {U : Set X}
    {κ : Kernel X Y} [IsMarkovKernel κ] (mU : MeasurableSet U)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s)
    (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, (T).symm (A (x,t+g x)) ∈ U)
    {K : Set Y} (hK : IsClosed K)
    (supp : ∀ᵐ x ∂(volume.restrict U), κ x Kᶜ = 0)
    {a : Z → Measure Y} (pa : ∀ x, IsProbabilityMeasure (a x))
    (ta : PhaseChartTransportTrace μ B s A g κ a) :
    ∀ᵐ x ∂μ.restrict B, a x Kᶜ = 0 := by
  let H (z : Z × ℝ) := (T).symm (A (z.1,z.2+g z.1))
  have mp := (phase_coordinate_measurePreserving (d:=d)).symm (T).toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving H ν (volume : Measure X) :=
    mp.comp (hA.comp (graphShear_measurePreserving μ hg))
  have supp' : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 s), κ (H z) Kᶜ = 0 := by
    apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).mpr
    filter_upwards [hp.quasiMeasurePreserving.ae ((ae_restrict_iff' mU).mp supp)] with z h hz
    exact h (inside z.1 hz.1 z.2 hz.2)
  rw [← Measure.prod_restrict] at supp'
  filter_upwards [ta,ae_ae_of_ae_prod supp'] with x ⟨F,pF,eF,lF⟩ sx
  letI : ∀ t, IsProbabilityMeasure (F t) := pF
  letI : IsProbabilityMeasure (a x) := pa x
  apply inward_wasserstein_endpoint_supported hs hK _ lF
  filter_upwards [eF,sx] with t ht tx
  change F t Kᶜ = 0
  rw [ht]
  exact tx

theorem phase_equal_chart_endpoints_zero_observable_approach
    {A : Z × ℝ → E} {g : Z → ℝ} {B : Set Z} {s : ℝ}
    {κ η : Kernel X Y} {a : Z → Measure Y} (pa : ∀ x, IsProbabilityMeasure (a x))
    (ta : PhaseChartTransportTrace μ B s A g κ a)
    (tb : PhaseChartTransportTrace μ B s A g η a)
    {f : Y → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∀ᵐ x ∂μ.restrict B, ∃ u : ℝ → ℝ,
      u =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] (fun t ↦
        (∫ y, f y ∂κ ((T).symm (A (x,t+g x)))) -
        ∫ y, f y ∂η ((T).symm (A (x,t+g x)))) ∧
      Tendsto u (𝓝[Ioc 0 s] 0) (𝓝 0) := by
  filter_upwards [ta,tb] with x ⟨α,pα,eα,lα⟩ ⟨β,pβ,eβ,lβ⟩
  letI : IsProbabilityMeasure (a x) := pa x
  letI : ∀ t, IsProbabilityMeasure (α t) := pα
  letI : ∀ t, IsProbabilityMeasure (β t) := pβ
  refine ⟨fun t ↦ (∫ y, f y ∂α t) - ∫ y, f y ∂β t, ?_,?_⟩
  · filter_upwards [eα,eβ] with t ea eb
    change (∫ y, f y ∂α t) - (∫ y, f y ∂β t) = _
    rw [ea,eb]
  · have al := wassersteinSquared_tendsto_integral_compact α (a x) lα hf hfc
    have bl := wassersteinSquared_tendsto_integral_compact β (a x) lβ hf hfc
    let c : ℝ := ∫ y, f y ∂a x
    have al' : Tendsto (fun j ↦ ∫ y, f y ∂α j) (𝓝[Ioc 0 s] 0) (𝓝 c) := al
    have bl' : Tendsto (fun j ↦ ∫ y, f y ∂β j) (𝓝[Ioc 0 s] 0) (𝓝 c) := bl
    have L := al'.sub bl'
    have hz : c-c = 0 := sub_self c
    rw [hz] at L
    exact L

#print axioms phase_boundary_implies_chart_transportTrace_eq
#print axioms phase_chart_trace_supported
#print axioms phase_equal_chart_endpoints_zero_observable_approach
end
end WassersteinHarmonicMapUniqueness
