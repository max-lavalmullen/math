import MathProofs.WassersteinTraceTVLimit
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Thickening

/-! Finite, arbitrarily fine partitions into continuity cells on a compact
metric space, and their exact weak-measure convergence. -/
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem null_frontier_finset_sup {K : Type*} (μ : Measure X) (U : K → Set X)
    (hU : ∀ j, μ (frontier (U j)) = 0) (s : Finset K) :
    μ (frontier (s.sup U)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sup_insert]
      exact measure_mono_null (frontier_union_subset _ _)
        (measure_union_null (measure_mono_null inter_subset_left (hU a))
          (measure_mono_null inter_subset_right ih))

theorem fine_null_frontier_partition [CompactSpace X] (μ : Measure X) [SFinite μ]
    (r : ℝ) (hr : 0 < r) :
    ∃ (k : ℕ) (C : Fin k → Set X) (centers : Fin k → X),
      (⋃ j, C j = univ) ∧ Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
      (∀ j, MeasurableSet (C j)) ∧ (∀ j, μ (frontier (C j)) = 0) ∧
      ∀ j, C j ⊆ ball (centers j) r := by
  classical
  have hx (x : X) : ∃ t ∈ Ioo (0:ℝ) r, μ (frontier (ball x t)) = 0 := by
    simpa only [Metric.thickening_singleton] using exists_null_frontier_thickening μ ({x}:Set X) hr
  choose ρ hρ hμ using hx
  let U (x : X) := ball x (ρ x)
  have hc : (univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_ball_self (hρ x).1⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ ↦ isOpen_ball) hc
  let R : Fin (Fintype.card ↥s) ≃ ↥s := (Fintype.equivFin ↥s).symm
  let center (j : Fin (Fintype.card ↥s)) : X := R j
  let V (j : Fin (Fintype.card ↥s)) := U (center j)
  let C := disjointed V
  have hVu : ⋃ j, V j = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨R.symm ⟨y,hys⟩,?_⟩
    simpa [V,center] using hxy
  refine ⟨Fintype.card ↥s,C,center,(iUnion_disjointed (f:=V)).trans hVu,
    disjoint_disjointed V, ?_,?_,?_⟩
  · intro i
    change MeasurableSet (disjointed V i)
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact measurableSet_ball.diff (MeasurableSet.biUnion (Finset.Iio i).countable_toSet
      (fun _ _ ↦ measurableSet_ball))
  · intro i
    change μ (frontier (disjointed V i)) = 0
    rw [disjointed_apply,sdiff_eq]
    have hn : μ (frontier (((Finset.Iio i).sup V)ᶜ)) = 0 := by
      rw [frontier_compl]
      exact null_frontier_finset_sup μ V (fun j ↦ hμ (center j)) _
    exact measure_mono_null (frontier_inter_subset _ _)
      (measure_union_null (measure_mono_null inter_subset_left (hμ (center i)))
        (measure_mono_null inter_subset_right hn))
  · intro j
    exact (disjointed_subset V j).trans (ball_subset_ball (hρ (center j)).2.le)

theorem continuity_cells_converge_weakly
    [HasOuterApproxClosed X] (μ : ProbabilityMeasure X) (μs : ℕ → ProbabilityMeasure X)
    (hw : Tendsto μs atTop (𝓝 μ)) (C : Set X) (hC : (μ:Measure X) (frontier C) = 0) :
    Tendsto (fun n ↦ (μs n : Measure X).real C) atTop (𝓝 ((μ:Measure X).real C)) := by
  exact (ENNReal.tendsto_toReal (measure_ne_top (μ:Measure X) C)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hC)

#print axioms fine_null_frontier_partition
#print axioms continuity_cells_converge_weakly

end
end WassersteinHarmonicMapUniqueness
