import MathProofs.WassersteinGraphHausdorff
import MathProofs.WassersteinSurfaceTraceAssembly

/-! Hausdorff-surface trace assembly for a finite Lipschitz parametrization
cover. Dominated convergence uses the surface measure, not a chosen graph. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "D" => (Module.finrank ℝ X : ℝ)

theorem hausdorff_plaque_absolutelyContinuous_map {A : X → Y} {K : ℝ≥0}
    (lip : LipschitzWith K A) (B : Set X) :
    (μH[D] : Measure Y).restrict (A '' B) ≪ (volume.restrict B).map A := by
  apply Measure.AbsolutelyContinuous.mk
  intro S mS h
  rw [Measure.map_apply lip.continuous.measurable mS,
    Measure.restrict_apply (lip.continuous.measurable mS)] at h
  rw [Measure.restrict_apply mS]
  have same : S ∩ A '' B = A '' (A ⁻¹' S ∩ B) := by
    ext y
    constructor
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
    · rintro ⟨x,⟨hx,hb⟩,rfl⟩
      exact ⟨hx,⟨x,hb,rfl⟩⟩
  rw [same]
  exact vertical_lipschitz_surface_null lip h

theorem finite_lipschitz_plaque_trace_assembly {J : Type*}
    (s : Finset J) (U : Set Y) (mU : MeasurableSet U)
    (A : J → X → Y) (B : J → Set X)
    (K : J → ℝ≥0) (lip : ∀ j ∈ s, LipschitzWith (K j) (A j))
    (cover : U ⊆ ⋃ j ∈ (s : Set J), A j '' (B j))
    {f : ℕ → Y → ℝ} (hf : ∀ n, Measurable (f n))
    {g : J → X → ℝ}
    (lim : ∀ j ∈ s, TendstoInMeasure (volume.restrict (B j)) (fun n ↦ f n ∘ A j) atTop (g j)) :
    ∃ (k : ℕ → ℕ) (b : Y → ℝ), StrictMono k ∧ Measurable b ∧
      (∀ j ∈ s, b ∘ A j =ᵐ[volume.restrict (B j)] g j) ∧
      ∀ᵐ y ∂(μH[D] : Measure Y).restrict U,
        Tendsto (fun n ↦ f (k n) y) atTop (𝓝 (b y)) := by
  let σ := (μH[D] : Measure Y).restrict U
  refine finite_chart_limits_assemble s (fun j ↦ A j '' B j) A
    (fun j ↦ volume.restrict (B j)) σ (fun j hj ↦ (lip j hj).continuous.measurable) ?_ ?_ hf lim
  · apply restrict_eq_self_of_ae_mem
    exact (ae_restrict_mem mU).mono fun _ h ↦ cover h
  · intro j hj
    exact (Measure.restrict_mono_measure Measure.restrict_le_self _).absolutelyContinuous.trans
      (hausdorff_plaque_absolutelyContinuous_map (lip j hj) (B j))

#print axioms hausdorff_plaque_absolutelyContinuous_map
#print axioms finite_lipschitz_plaque_trace_assembly
end
end WassersteinHarmonicMapUniqueness
