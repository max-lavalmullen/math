import MathProofs.WassersteinVerticalCoordinates
import MathProofs.WassersteinFoldedSobolevEstimates

/-! The folded Sobolev estimates hold on the actual coordinate
epigraphs in Euclidean space, not just an abstract fold. -/
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)
local notation "ℒ" => (volume : Measure E)

def euclideanVerticalLinearEquiv (i : Fin (d+1)) : (X × ℝ) ≃ₗ[ℝ] E where
  toFun := vertical_coord i
  invFun y := (fun j ↦ y (i.succAbove j), y i)
  left_inv z := by
    apply Prod.ext
    · funext j
      simp [vertical_coord,Fin.insertNth_apply_succAbove]
    · simp [vertical_coord]
  right_inv y := by
    ext j
    change Fin.insertNth (α := fun _ ↦ ℝ) i (y i) (fun k ↦ y (i.succAbove k)) j = y j
    by_cases e : j = i
    · subst j; simp
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
      simp [Fin.insertNth_apply_succAbove]
  map_add' z w := by
    ext j
    change Fin.insertNth (α := fun _ ↦ ℝ) i (z.2+w.2) (z.1+w.1) j =
      Fin.insertNth (α := fun _ ↦ ℝ) i z.2 z.1 j + Fin.insertNth (α := fun _ ↦ ℝ) i w.2 w.1 j
    by_cases e : j = i
    · subst j; simp
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
      simp [Fin.insertNth_apply_succAbove]
  map_smul' r z := by
    ext j
    change Fin.insertNth (α := fun _ ↦ ℝ) i (r*z.2) (r • z.1) j =
      r * Fin.insertNth (α := fun _ ↦ ℝ) i z.2 z.1 j
    by_cases e : j = i
    · subst j; simp
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
      simp [Fin.insertNth_apply_succAbove]

def euclideanVerticalChart (i : Fin (d+1)) : (X × ℝ) ≃ᵐ E :=
  (euclideanVerticalLinearEquiv i).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem euclideanVerticalChart_preserving (i : Fin (d+1)) :
    MeasurePreserving (euclideanVerticalChart i) ((volume : Measure X).prod volume) ℒ :=
  vertical_coord_measurePreserving i

theorem euclidean_graph_fold_compact_smooth (i : Fin (d+1))
    {g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let A := euclideanVerticalChart i
    let F := physicalGraphFold A g
    let U := A.symm ⁻¹' graphEpigraph g
    ∃ (C : ℝ≥0) (a : MemLp (f ∘ F) 2 ℒ) (b : MemLp (gradient (f ∘ F)) 2 ℒ),
      (a.toLp _,b.toLp _) ∈ zeroDirichletGraph (Set.univ : Set E) ∧
      ‖a.toLp (f ∘ F)‖^2 = 2*(∫ x in U, (f x)^2) ∧
      ‖b.toLp (gradient (f ∘ F))‖^2 ≤ 2*(C:ℝ)^2*(∫ x in U, ‖gradient f x‖^2) := by
  dsimp only
  let L := (euclideanVerticalLinearEquiv i).toContinuousLinearEquiv
  have hA : LipschitzWith ‖L.toContinuousLinearMap‖₊ (euclideanVerticalChart i) :=
    L.toContinuousLinearMap.lipschitz
  have hAi : LipschitzWith ‖L.symm.toContinuousLinearMap‖₊ (euclideanVerticalChart i).symm :=
    L.symm.toContinuousLinearMap.lipschitz
  have hF := physicalGraphFold_lip hA hAi hg
  have hcF := physicalGraphFold_compact_support hA hAi hg hc
  have map := physicalGraphFold_map (euclideanVerticalChart i) (euclideanVerticalChart_preserving i)
    hg.continuous.measurable
  exact ⟨_,folded_compact_smooth_graph hF map hf hc hcF⟩

#print axioms euclideanVerticalChart_preserving
#print axioms euclidean_graph_fold_compact_smooth
end
end WassersteinHarmonicMapUniqueness
