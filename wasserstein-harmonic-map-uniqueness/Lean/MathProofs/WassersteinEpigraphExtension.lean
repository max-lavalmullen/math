import MathProofs.WassersteinEuclideanGraphFold
import MathProofs.WassersteinFoldedGraphClosure

/-! Actual global Sobolev extension from the joint restricted closure
of smooth test functions on a Lipschitz epigraph. To apply this to an
arbitrary weak interior pair still requires interior density. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff ENNReal NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)
local notation "ℒ" => (volume : Measure E)

theorem euclidean_epigraph_open (i : Fin (d+1)) {g : X → ℝ} (hg : Continuous g) :
    IsOpen ((euclideanVerticalChart i).symm ⁻¹' graphEpigraph g) :=
  (isOpen_lt (hg.comp continuous_fst) continuous_snd).preimage
    (euclideanVerticalLinearEquiv i).toContinuousLinearEquiv.symm.continuous

theorem euclidean_epigraph_extension_of_graph_limit (i : Fin (d+1))
    {g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {f : ℕ → E → ℝ} (sm : ∀ n, ContDiff ℝ ∞ (f n)) (cp : ∀ n, HasCompactSupport (f n))
    {u : Lp ℝ 2 ℒ} {v : Lp E 2 ℒ}
    (cl : let o := (euclidean_epigraph_open i hg.continuous).measurableSet
      Tendsto (fun n ↦ vectorLpCut o ((smooth_test_l2 (sm n) (cp n)).toLp (f n)))
      atTop (𝓝 (vectorLpCut o u)))
    (cg : let o := (euclidean_epigraph_open i hg.continuous).measurableSet
      Tendsto (fun n ↦ vectorLpCut o ((smooth_gradient_l2 (sm n) (cp n)).toLp (gradient (f n))))
      atTop (𝓝 (vectorLpCut o v))) :
    let o := (euclidean_epigraph_open i hg.continuous).measurableSet
    ∃ w : zeroDirichletGraph (Set.univ : Set E),
      vectorLpCut o w.val.1 = vectorLpCut o u ∧ vectorLpCut o w.val.2 = vectorLpCut o v := by
  let A := euclideanVerticalChart i
  let L := (euclideanVerticalLinearEquiv i).toContinuousLinearEquiv
  have hA : LipschitzWith ‖L.toContinuousLinearMap‖₊ A := L.toContinuousLinearMap.lipschitz
  have hAi : LipschitzWith ‖L.symm.toContinuousLinearMap‖₊ A.symm :=
    L.symm.toContinuousLinearMap.lipschitz
  have hF := physicalGraphFold_lip hA hAi hg
  have map := physicalGraphFold_map A (euclideanVerticalChart_preserving i) hg.continuous.measurable
  have idF (x : E) (hx : x ∈ A.symm ⁻¹' graphEpigraph g) : physicalGraphFold A g x = x := by
    have H : g (A.symm x).1 < (A.symm x).2 := hx
    have eq : graphFold g (A.symm x) = A.symm x := by
      apply Prod.ext
      · rfl
      · change g (A.symm x).1 + |(A.symm x).2-g (A.symm x).1| = (A.symm x).2
        rw [abs_of_pos (sub_pos.mpr H)]
        ring
    rw [physicalGraphFold,eq,A.apply_symm_apply]
  exact folded_graph_extension_of_interior_limit hF (euclidean_epigraph_open i hg.continuous)
    map idF sm cp (fun n ↦ physicalGraphFold_compact_support hA hAi hg (cp n)) cl cg

#print axioms euclidean_epigraph_open
#print axioms euclidean_epigraph_extension_of_graph_limit
end
end WassersteinHarmonicMapUniqueness
