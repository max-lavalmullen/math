import MathProofs.WassersteinActualInteriorSegment
import MathProofs.WassersteinClosedSegmentExhaustion

/-! Preserve the original chart law, original projected velocity, and
continuous endpoint representative in the regularized line construction. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2600000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem actual_line_closed_segment_upper {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (sκ : ∀ᵐ x ∂(volume.restrict ((T) ⁻¹' Ω)), κ x Kᶜ = 0)
    {A : Z×ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω) :
    ∀ᵐ x ∂μ.restrict B, ∃ β : ℝ → ProbabilityMeasure K, ∃ l : Kernel ℝ Y,
      IsMarkovKernel l ∧ ContinuousOn β (Icc 0 s) ∧
      (∀ u, l u = κ (phaseLineSource A g x u)) ∧
      (∀ᵐ u ∂phaseLineTime s, confinedLaw (β u) = l u) ∧
      let ρ := (phaseLineTime s).compProd l
      let V (p : ℝ×Y) := phaseDirectionalVelocity e v (phaseLineSource A g x p.1,p.2)
      Integrable ((Ioc 0 s).indicator
        (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂l u)) volume ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s →
        wassersteinSquared (confinedLaw (β a)) (confinedLaw (β b)) ≤ ENNReal.ofReal ((b-a)*
          ∫ t in Ioc a b, (Ioc 0 s).indicator
            (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂l u) t) := by
  have good := actual_line_interior_segment_upper oΩ bΩ ch hv mv hK neK sκ hA line
    hg hB hs inside
  filter_upwards [good] with x hx
  obtain ⟨β,l,il,cβ,ls,mβ,h⟩ := hx
  refine ⟨β,l,il,cβ,ls,mβ,?_⟩
  intro V
  obtain ⟨iA,bound⟩ := h
  refine ⟨iA,confined_closed_segment_upper hK neK cβ iA ?_ bound⟩
  intro t
  exact indicator_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) _

#print axioms actual_line_closed_segment_upper
end
end WassersteinHarmonicMapUniqueness
