import MathProofs.WassersteinLineContinuityEquation

/-! The actual projected kinetic action is integrable along almost
every segment, including against its continuous law representative. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1300000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem phaseLine_integrable_pull_of_inside {Ω : Set E} (mΩ : MeasurableSet Ω)
    {A : Z×ℝ → E} (hA : MeasurePreserving A ν ℒ)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω)
    {F : X → ℝ} (iF : Integrable F ((volume : Measure X).restrict ((T) ⁻¹' Ω))) :
    ∀ᵐ x ∂μ.restrict B, IntegrableOn (fun t ↦ F (phaseLineSource A g x t)) (Ioc 0 s) := by
  let U := (T) ⁻¹' Ω
  have mU : MeasurableSet U := mΩ.preimage (T).continuous.measurable
  let C := B ×ˢ Ioc 0 s
  have mC : MeasurableSet C := hB.prod measurableSet_Ioc
  let H (z : Z×ℝ) := phaseLineSource A g z.1 z.2
  have mp : MeasurePreserving H ν (volume : Measure X) :=
    (((phase_coordinate_measurePreserving (d:=d+1)).symm
      (T).toHomeomorph.toMeasurableEquiv).comp hA).comp (graphShear_measurePreserving μ hg)
  have hImg : ∀ᵐ x ∂((ν).restrict C).map H, x ∈ U := by
    apply (ae_map_iff mp.measurable.aemeasurable mU).mpr
    filter_upwards [ae_restrict_mem mC] with z hz
    change T ((T).symm (A (z.1,z.2+g z.1))) ∈ Ω
    rw [(T).apply_symm_apply]
    exact inside z.1 hz.1 z.2 hz.2
  have L : ((ν).restrict C).map H ≤ (volume : Measure X).restrict U := by
    calc
      _ = (((ν).restrict C).map H).restrict U := (restrict_eq_self_of_ae_mem hImg).symm
      _ ≤ ((ν).map H).restrict U :=
        restrict_mono_measure (Measure.map_mono restrict_le_self mp.measurable) U
      _ = _ := by rw [mp.map_eq]
  have hF := iF.mono_measure L
  have J : Integrable (F ∘ H) ((ν).restrict C) :=
    (integrable_map_measure hF.aestronglyMeasurable mp.measurable.aemeasurable).mp hF
  rw [show C = B ×ˢ Ioc 0 s from rfl, ← Measure.prod_restrict] at J
  exact J.prod_right_ae

theorem phaseLine_projected_action_finite {Ω : Set E} (mΩ : MeasurableSet Ω)
    {A : Z×ℝ → E} (hA : MeasurePreserving A ν ℒ)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (e : E) :
    let Q (x : X) (y : Y) := ‖dualEuclidean q (phaseDirectionalVelocity e v (x,y))‖^2
    ∀ᵐ x ∂μ.restrict B,
      IntegrableOn (fun t ↦ ∫ y, Q (phaseLineSource A g x t) y ∂κ (phaseLineSource A g x t)) (Ioc 0 s) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        Integrable (Q (phaseLineSource A g x t)) (κ (phaseLineSource A g x t)) := by
  dsimp only
  have hF := phase_directional_action_integrable hv e
  have iF := integral_fiber_integrable hF
  have time := phaseLine_integrable_pull_of_inside mΩ hA hg hB inside iF
  have state := phaseLine_ae_pull_of_inside mΩ hA hg hB inside
    ((Measure.integrable_compProd_iff hF.aestronglyMeasurable).mp hF).1
  filter_upwards [time,state] with x hx hy
  exact ⟨hx,hy⟩

theorem phaseLine_representative_action_finite {Ω : Set E} (mΩ : MeasurableSet Ω)
    {A : Z×ℝ → E} (hA : MeasurePreserving A ν ℒ)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (e : E) {K : Set Y} :
    let Q (x : X) (y : Y) := ‖dualEuclidean q (phaseDirectionalVelocity e v (x,y))‖^2
    ∀ᵐ x ∂μ.restrict B, ∀ β : ℝ → ProbabilityMeasure K,
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        confinedLaw (β t) = κ (phaseLineSource A g x t)) →
      IntegrableOn (fun t ↦ ∫ y, Q (phaseLineSource A g x t) y ∂confinedLaw (β t)) (Ioc 0 s) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        Integrable (Q (phaseLineSource A g x t)) (confinedLaw (β t)) := by
  dsimp only
  filter_upwards [phaseLine_projected_action_finite mΩ hA hg hB inside hv e] with x hx
  intro β hβ
  refine ⟨hx.1.congr (hβ.mono ?_),?_⟩
  · intro t ht
    change (∫ y, ‖dualEuclidean q (phaseDirectionalVelocity e v (phaseLineSource A g x t,y))‖^2
      ∂κ (phaseLineSource A g x t)) =
      ∫ y, ‖dualEuclidean q (phaseDirectionalVelocity e v (phaseLineSource A g x t,y))‖^2
      ∂confinedLaw (β t)
    rw [ht]
  · filter_upwards [hβ,hx.2] with t ht h
    rw [ht]
    exact h

#print axioms phaseLine_integrable_pull_of_inside
#print axioms phaseLine_projected_action_finite
#print axioms phaseLine_representative_action_finite
end
end WassersteinHarmonicMapUniqueness
