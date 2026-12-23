import MathProofs.WassersteinHarmonicMapUniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! A common countable family approximates both values and full first
derivatives of smooth compact ambient observables on the compact target. -/
open MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1200000
variable {q : ℕ}
local notation "Y" => Coord q

theorem compact_target_has_countable_uniform_jet_tests {K : Set Y} (hK : IsCompact K) :
    ∃ f : ℕ → Y → ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
      ∀ (g : Y → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
        ∀ ε > (0 : ℝ), ∃ n : ℕ, ∀ y ∈ K,
          ‖f n y-g y‖ < ε ∧ ‖fderiv ℝ (f n) y-fderiv ℝ g y‖ < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := {r : Y → ℝ // ContDiff ℝ ∞ r ∧ HasCompactSupport r}
  let J : S → C(K,ℝ) × C(K,Y →L[ℝ] ℝ) := fun r ↦
    (⟨fun y ↦ r.val y,r.property.1.continuous.comp continuous_subtype_val⟩,
      ⟨fun y ↦ fderiv ℝ r.val y,
        (r.property.1.continuous_fderiv (by simp)).comp continuous_subtype_val⟩)
  let T := range J
  letI : Nonempty T := ⟨⟨J ⟨0,contDiff_const,HasCompactSupport.zero⟩,mem_range_self _⟩⟩
  obtain ⟨u,du⟩ := exists_dense_seq T
  choose v hv using fun n : ℕ ↦ (u n).property
  refine ⟨fun n ↦ (v n).val,fun n ↦ (v n).property,?_⟩
  intro g gs gc ε ep
  let w : S := ⟨g,gs,gc⟩
  let wt : T := ⟨J w,mem_range_self w⟩
  obtain ⟨n,hn⟩ := du.exists_dist_lt wt ep
  have D : dist (J (v n)) (J w) < ε := by
    change dist (J w) (u n).val < ε at hn
    rw [hv,dist_comm]
    exact hn
  refine ⟨n,?_⟩
  intro y hy
  let z : K := ⟨y,hy⟩
  have L₁ : ‖(J (v n)).1-(J w).1‖ ≤ dist (J (v n)) (J w) := by
    rw [Prod.dist_eq]
    rw [dist_eq_norm ((J (v n)).1) ((J w).1)]
    exact le_max_left _ _
  have L₂ : ‖(J (v n)).2-(J w).2‖ ≤ dist (J (v n)) (J w) := by
    rw [Prod.dist_eq]
    rw [dist_eq_norm ((J (v n)).2) ((J w).2)]
    exact le_max_right _ _
  exact ⟨((ContinuousMap.norm_coe_le_norm ((J (v n)).1-(J w).1) z).trans L₁).trans_lt D,
    ((ContinuousMap.norm_coe_le_norm ((J (v n)).2-(J w).2) z).trans L₂).trans_lt D⟩

#print axioms compact_target_has_countable_uniform_jet_tests
end
end WassersteinHarmonicMapUniqueness
