import MathProofs.WassersteinContinuityCells
import MathProofs.WassersteinCellAverages

/-! Null reference-measure cells can be absorbed without changing the step
function almost everywhere or compromising continuity of the cells. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem absorb_null_cells (μ ν : Measure X) [IsFiniteMeasure ν] (hν : ν univ ≠ 0)
    {k : ℕ} (C : Fin k → Set X)
    (hcover : ⋃ j, C j = univ) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hm : ∀ j, MeasurableSet (C j)) (hn : ∀ j, μ (frontier (C j)) = 0)
    (v : Fin k → ℝ) :
    ∃ (l : ℕ) (D : Fin l → Set X) (w : Fin l → ℝ),
      (⋃ j, D j = univ) ∧ Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
      (∀ j, MeasurableSet (D j)) ∧ (∀ j, μ (frontier (D j)) = 0) ∧
      (∀ j, 0 < ν.real (D j)) ∧ partitionStep C v =ᵐ[ν] partitionStep D w := by
  classical
  let P := {j : Fin k // 0 < ν.real (C j)}
  have hνc (j : Fin k) (hz : ¬ 0 < ν.real (C j)) : ν (C j) = 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (C j))]
    change ENNReal.ofReal (ν.real (C j)) = 0
    rw [le_antisymm (le_of_not_gt hz) measureReal_nonneg, ENNReal.ofReal_zero]
  have hne : Nonempty P := by
    by_contra! h
    apply hν
    rw [← hcover]
    apply measure_iUnion_null
    intro i
    exact hνc i fun hp ↦ h ⟨⟨i,hp⟩⟩
  let j₀ : P := Classical.choice hne
  let l := Fintype.card P
  let R : P ≃ Fin l := Fintype.equivFin P
  let a (i : Fin k) : Fin l := if h : 0 < ν.real (C i) then R ⟨i,h⟩ else R j₀
  let S (j : Fin l) := Finset.univ.filter (fun i ↦ a i = j)
  let D (j : Fin l) := (S j).sup C
  let w (j : Fin l) := v (R.symm j).val
  have memD (j : Fin l) (x : X) : x ∈ D j ↔ ∃ i, a i = j ∧ x ∈ C i := by
    unfold D S
    simp only [Finset.sup_set_eq_biUnion, mem_iUnion, Finset.mem_filter, Finset.mem_univ,true_and]
    simp only [exists_prop]
  have hDc : ⋃ j, D j = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ i, C i := by rw [hcover]; exact mem_univ x
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨a i,(memD _ _).mpr ⟨i,rfl,hi⟩⟩
  have hDd : Pairwise fun i j ↦ Disjoint (D i) (D j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨i',hi',hxi⟩ := (memD _ _).mp hi
    obtain ⟨j',hj',hxj⟩ := (memD _ _).mp hj
    have hn' : i' ≠ j' := fun h ↦ hij (hi'.symm.trans (h ▸ hj'))
    exact Set.disjoint_left.mp (hdisj hn') hxi hxj
  have hDm (j : Fin l) : MeasurableSet (D j) := by
    unfold D
    rw [Finset.sup_set_eq_biUnion]
    exact MeasurableSet.biUnion (S j).countable_toSet fun i _ ↦ hm i
  refine ⟨l,D,w,hDc,hDd,hDm,(fun j ↦ null_frontier_finset_sup μ C hn (S j)),?_,?_⟩
  · intro j
    let i := R.symm j
    have ha : a i.val = j := by simp [a,i.property,i]
    exact i.property.trans_le (measureReal_mono fun x hx ↦ (memD j x).mpr ⟨i.val,ha,hx⟩)
  · have hnull : ν (⋃ i : Fin k, if 0 < ν.real (C i) then ∅ else C i) = 0 := by
      apply measure_iUnion_null
      intro i
      by_cases h : 0 < ν.real (C i)
      · simp [h]
      · simp [h,hνc i h]
    have hae : ∀ᵐ x ∂ν, x ∉ ⋃ i : Fin k, if 0 < ν.real (C i) then ∅ else C i := ae_iff.mpr (by simpa only [not_not, setOf_mem_eq] using hnull)
    filter_upwards [hae] with x hx
    have hx' : x ∈ ⋃ i, C i := by rw [hcover]; exact mem_univ _
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    have hp : 0 < ν.real (C i) := by
      by_contra! hp
      apply hx
      exact mem_iUnion.mpr ⟨i,by simp [not_lt.mpr hp,hi]⟩
    have ha : a i = R ⟨i,hp⟩ := dif_pos hp
    rw [partitionStep_apply_cell C v hdisj hi,
      partitionStep_apply_cell D w hDd ((memD (a i) x).mpr ⟨i,rfl,hi⟩),ha]
    simp [w]

#print axioms absorb_null_cells

end
end WassersteinHarmonicMapUniqueness
