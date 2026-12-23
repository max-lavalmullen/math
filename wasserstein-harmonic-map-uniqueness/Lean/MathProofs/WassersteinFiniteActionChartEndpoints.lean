import MathProofs.WassersteinChartWeakProbabilityTrace
import MathProofs.WassersteinCompactWeakToTransport
import MathProofs.WassersteinBoundaryToMetricTrace

/-! Existence of an actual squared-Wasserstein inward endpoint on
almost every line of each Lipschitz plaque, for the original compact
finite-action kernel. This is a chart-local existence result. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1200000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem finite_action_chart_transport_endpoints {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (cκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω) :
    ∃ a : Z → ProbabilityMeasure K,
      PhaseChartTransportTrace μ B s A g κ
        (fun x ↦ (a x : Measure K).map Subtype.val) := by
  classical
  have H := finite_action_chart_weak_probability_trace oΩ bΩ ch hv hK neK cκ hA line hg hB hs inside
  let p₀ : ProbabilityMeasure K :=
    ⟨Measure.dirac (⟨neK.choose,neK.choose_spec⟩ : K),Measure.dirac.isProbabilityMeasure⟩
  let Good (x : Z) := ∃ (a : ProbabilityMeasure K) (β : ℝ → ProbabilityMeasure K),
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
      (β t : Measure K).map Subtype.val = κ ((T).symm (A (x,t+g x)))) ∧
    Tendsto β (𝓝[Ioc 0 s] 0) (𝓝 a)
  let a (x : Z) := if hx : Good x then hx.choose else p₀
  refine ⟨a,?_⟩
  change ∀ᵐ x ∂μ.restrict B, Good x at H
  filter_upwards [H] with x hx
  obtain ⟨β,eβ,lβ⟩ := hx.choose_spec
  have ax : a x = hx.choose := dif_pos hx
  rw [ax]
  refine ⟨(fun t ↦ (β t : Measure K).map Subtype.val),fun t ↦ ?_,eβ,
    probability_pushforward_transport_of_weak_on_compact hK neK β hx.choose lβ⟩
  exact ((β t).map (measurable_subtype_coe.aemeasurable)).property

#print axioms finite_action_chart_transport_endpoints
end
end WassersteinHarmonicMapUniqueness
