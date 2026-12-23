import MathProofs.WassersteinFiniteTraceSubsequence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Assemble an intrinsic surface representative from overlapping chart
traces, using one subsequence of a common global smooth sequence. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem finite_chart_limits_assemble {J X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset J) (C : J → Set Y) (A : J → X → Y) (μ : J → Measure X) (σ : Measure Y)
    (hA : ∀ j ∈ s, Measurable (A j))
    (cover : σ.restrict (⋃ j ∈ (s : Set J), C j) = σ)
    (cov : ∀ j ∈ s, σ.restrict (C j) ≪ (μ j).map (A j))
    {f : ℕ → Y → ℝ} (hf : ∀ n, Measurable (f n))
    {g : J → X → ℝ}
    (lim : ∀ j ∈ s, TendstoInMeasure (μ j) (fun n ↦ f n ∘ A j) atTop (g j)) :
    ∃ (k : ℕ → ℕ) (b : Y → ℝ), StrictMono k ∧ Measurable b ∧
      (∀ j ∈ s, b ∘ A j =ᵐ[μ j] g j) ∧
      ∀ᵐ y ∂σ, Tendsto (fun n ↦ f (k n) y) atTop (𝓝 (b y)) := by
  obtain ⟨k,hk,T⟩ := finite_chart_common_ae_subsequence s lim
  let b (y : Y) := Filter.limsup (fun n ↦ f (k n) y) atTop
  have mb : Measurable b := Measurable.limsup (fun n ↦ hf (k n))
  have matchChart (j : J) (hj : j ∈ s) : b ∘ A j =ᵐ[μ j] g j := by
    filter_upwards [T j hj] with x hx
    exact hx.limsup_eq
  refine ⟨k,b,hk,mb,matchChart,?_⟩
  have mbad := measurableSet_tendsto_fun (l := atTop) (fun n ↦ hf (k n)) mb
  rw [← cover]
  apply (ae_restrict_biUnion_finset_iff C s _).2
  intro j hj
  apply (cov j hj).ae_le
  apply (ae_map_iff (hA j hj).aemeasurable mbad).2
  filter_upwards [T j hj,matchChart j hj] with x hx hx'
  change b (A j x) = g j x at hx'
  rw [hx']
  exact hx

theorem bounded_surface_limit_representation {Y Z : Type*} [MeasurableSpace Y]
    {σ : Measure Y} (ω : Z → Measure Y) (ac : ∀ z, ω z ≪ σ)
    (fin : ∀ z, IsFiniteMeasure (ω z))
    {f : ℕ → Y → ℝ} (hf : ∀ n, Measurable (f n)) {b : Y → ℝ}
    {M : ℝ} (bound : ∀ n, ∀ᵐ y ∂σ, ‖f n y‖ ≤ M)
    {k : ℕ → ℕ} (hk : StrictMono k)
    (surf : ∀ᵐ y ∂σ, Tendsto (fun n ↦ f (k n) y) atTop (𝓝 (b y)))
    {v : ℕ → Z → ℝ} {u : Z → ℝ}
    (rep : ∀ n z, v n z = ∫ y, f n y ∂ω z)
    (lim : ∀ z, Tendsto (fun n ↦ v n z) atTop (𝓝 (u z))) :
    ∀ z, u z = ∫ y, b y ∂ω z := by
  intro z
  letI := fin z
  have T := tendsto_integral_of_dominated_convergence (μ := ω z)
    (F := fun n ↦ f (k n)) (f := b) (fun _ ↦ M)
    (fun n ↦ (hf (k n)).aestronglyMeasurable) (integrable_const M)
    (fun n ↦ (ac z).ae_le (bound (k n))) ((ac z).ae_le surf)
  have R := ((lim z).comp hk.tendsto_atTop).congr' (Eventually.of_forall fun n ↦ rep (k n) z)
  exact tendsto_nhds_unique R T

#print axioms finite_chart_limits_assemble
#print axioms bounded_surface_limit_representation
end
end WassersteinHarmonicMapUniqueness
