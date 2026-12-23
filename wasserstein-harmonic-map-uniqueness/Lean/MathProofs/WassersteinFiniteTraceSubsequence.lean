import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! One index subsequence for all charts in a finite boundary atlas. -/
open MeasureTheory Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness

theorem finite_chart_common_ae_subsequence {J X : Type*} [MeasurableSpace X]
    (s : Finset J) {μ : J → Measure X} {f : J → ℕ → X → ℝ} {g : J → X → ℝ}
    (lim : ∀ j ∈ s, TendstoInMeasure (μ j) (f j) atTop (g j)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j ∈ s, ∀ᵐ x ∂μ j,
      Tendsto (fun n ↦ f j (k n) x) atTop (𝓝 (g j x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id,strictMono_id,fun j h ↦ (Finset.notMem_empty j h).elim⟩
  | @insert j s hj ih =>
    obtain ⟨k,km,ka⟩ := ih (fun i hi ↦ lim i (Finset.mem_insert_of_mem hi))
    have t : TendstoInMeasure (μ j) (fun n ↦ f j (k n)) atTop (g j) :=
      fun ε hε ↦ (lim j (Finset.mem_insert_self j s) ε hε).comp km.tendsto_atTop
    obtain ⟨l,lm,la⟩ := t.exists_seq_tendsto_ae
    refine ⟨k ∘ l,km.comp lm,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact la
    · exact (ka i hi).mono fun x hx ↦ hx.comp lm.tendsto_atTop

#print axioms finite_chart_common_ae_subsequence
end WassersteinHarmonicMapUniqueness
