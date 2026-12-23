import MathProofs.WassersteinContinuousLawLift
import MathProofs.WassersteinPhaseScalarSlice
import MathProofs.WassersteinCountableSmoothObservables

/-! An actual finite-action kernel has a continuous probability-law
representative along almost every complete source segment in a plaque. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {d q : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => (phaseCoordinatesToEuclidean (d+1))
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem finite_action_line_continuous_law {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (cκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0)
    {A : Z × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : Z → ℝ} (hg : Measurable g) {B : Set Z} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s) (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 s, A (x,t+g x) ∈ Ω) :
    ∀ᵐ x ∂μ.restrict B, ∃ β : ℝ → ProbabilityMeasure K,
      ContinuousOn β (Icc 0 s) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        confinedLaw (β t) = κ ((T).symm (A (x,t+g x))) := by
  classical
  let U := T ⁻¹' Ω
  have mu : MeasurableSet U := oΩ.measurableSet.preimage (T).continuous.measurable
  let H := fun z : Z × ℝ ↦ A (z.1,z.2+g z.1)
  have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  have mC := ((phase_coordinate_measurePreserving (d:=d+1)).symm (T).toHomeomorph.toMeasurableEquiv).comp hH
  have suppF : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 s), κ ((T).symm (H z)) Kᶜ = 0 := by
    apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).2
    filter_upwards [mC.quasiMeasurePreserving.ae ((ae_restrict_iff' mu).1 cκ)] with z hz hz'
    apply hz
    change T ((T).symm (H z)) ∈ Ω
    rw [(T).apply_symm_apply]
    exact inside z.1 hz'.1 z.2 hz'.2
  rw [← Measure.prod_restrict] at suppF
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨D,ds,dc,dd⟩ := (target_smooth_algebra_dense hK).exists_countable_dense_subset
  letI : Countable D := dc.to_subtype
  have has (r : D) : ∃ f : Y → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ x : K, r.val x = f x := ds r.property
  choose f fs fc fe using has
  have tests (r : D) : ∀ᵐ x ∂μ.restrict B, ∃ u : ℝ → ℝ,
      ContinuousOn u (Icc 0 s) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 s),
        (∫ y,f r y ∂κ ((T).symm (H (x,t)))) = u t := by
    obtain ⟨b,hb⟩ := finite_action_smooth_observable_inward_primitive oΩ bΩ ch hv hA line hg hB inside
      (fs r) (fc r)
    filter_upwards [hb] with x h
    exact ⟨_,h.1,h.2.2⟩
  filter_upwards [ae_ae_of_ae_prod suppF,ae_all_iff.mpr tests] with x hx htests
  choose u cu eq using htests
  let m (t : ℝ) := κ ((T).symm (H (x,t)))
  letI : ∀ t, IsProbabilityMeasure (m t) := fun t ↦ inferInstanceAs
    (IsProbabilityMeasure (κ ((T).symm (H (x,t)))))
  obtain ⟨β,cβ,mβ,_⟩ := probability_interval_of_ambient_moments hK neK hs m hx dd f fe u cu
    (ae_all_iff.mpr eq)
  exact ⟨β,cβ,mβ⟩

#print axioms finite_action_line_continuous_law
end
end WassersteinHarmonicMapUniqueness
