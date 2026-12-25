import MathProofs.OrderValueRarePanelPartition

namespace OrderValue
open MeasureTheory Filter Set Function
noncomputable section

/-- Every finite panel of stage evaluations of a nonnegative integrable
offer is realized exactly by one finite law. -/
theorem integral_stage_exact_panel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ x, 0≤Y x)
    {k : ℕ} (t : Fin k → ℝ) :
    ∃ n : ℕ, ∃ X : Law n, ∀ j, stop X (t j)=integralStage P Y (t j) := by
  classical
  let C := Fin k → Bool
  let n := Fintype.card C
  let E : Fin n ≃ C := (Fintype.equivFin C).symm
  let label : Ω → C := fun x j => decide (t j≤Y x)
  let s : Fin n → Set Ω := fun i => {x | label x=E i}
  have same (i : Fin n) : s i=⋂ j : Fin k, {x | label x j=E i j} := by
    ext x
    simp only [s,mem_setOf_eq,mem_iInter]
    exact ⟨fun h j => congrFun h j,fun h => funext h⟩
  have hs (i : Fin n) : MeasurableSet (s i) := by
    rw [same]
    apply MeasurableSet.iInter
    intro j
    by_cases h : E i j=true
    · simp only [h,label,decide_eq_true_eq]
      exact measurableSet_le measurable_const hy
    · have h0 : E i j=false := Bool.eq_false_iff.mpr h
      simp only [h0,label,decide_eq_false_iff_not]
      exact (measurableSet_le measurable_const hy).compl
  have hd : Pairwise (Disjoint on s) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x h1 h2
    exact ne (E.injective (h1.symm.trans h2))
  have cover : (⋃ i,s i)=univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨E.symm (label x), (E.apply_symm_apply _).symm⟩
  obtain ⟨X,A⟩ := partition_preserves_stop_panel P Y iy py s hs hd cover
  refine ⟨n,X,?_⟩
  intro j
  apply A (t j)
  intro i
  by_cases h : E i j=true
  · left
    intro x hx
    have K : label x j=E i j := congrFun hx j
    simpa only [label,h,decide_eq_true_eq] using K
  · right
    intro x hx
    have h0 : E i j=false := Bool.eq_false_iff.mpr h
    have K : label x j=E i j := congrFun hx j
    have C' : ¬t j≤Y x := by simpa only [label,h0,decide_eq_false_iff_not] using K
    exact le_of_lt (lt_of_not_ge C')

#print axioms integral_stage_exact_panel
end
end OrderValue
