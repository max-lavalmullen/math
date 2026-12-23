import MathProofs.OrderValueRarePanelPartition

namespace OrderValue
open MeasureTheory Set Function
noncomputable section

/-- The mean on each threshold cell preserves all the stop-loss evaluations.
Counting passed thresholds gives at most one more cell than thresholds,
even if the given threshold list is unsorted and has repetitions. -/
theorem integral_stage_bounded_exact_panel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ x, 0≤Y x)
    {k : ℕ} (t : Fin k → ℝ) :
    ∃ X : Law (k+1), stop X 0=integralStage P Y 0 ∧
      ∀ j, stop X (t j)=integralStage P Y (t j) := by
  classical
  let below (x : Ω) := Finset.univ.filter (fun j => t j ≤ Y x)
  let label (x : Ω) : Fin (k+1) :=
    ⟨(below x).card, Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin k))) (fun j => t j ≤ Y x))⟩
  let s (i : Fin (k+1)) : Set Ω := {x | label x=i}
  have hs (i : Fin (k+1)) : MeasurableSet (s i) := by
    have E : s i = ⋃ b : Finset (Fin k), ⋃ (_ : b.card = i.val),
        ⋂ j : Fin k, if j∈b then {x | t j≤Y x} else {x | ¬t j≤Y x} := by
      ext x
      simp only [s,mem_setOf_eq,mem_iUnion,mem_iInter]
      constructor
      · intro h
        refine ⟨below x,congrArg Fin.val h,?_⟩
        intro j
        by_cases hj : t j≤Y x <;> simp [below,hj,lt_of_not_ge]
      · rintro ⟨b,h,hj⟩
        apply Fin.ext
        change (below x).card = i.val
        have e : below x=b := by
          ext j
          specialize hj j
          by_cases hb : j∈b <;> simp_all [below]
        rwa [e]
    rw [E]
    apply MeasurableSet.iUnion
    intro b
    apply MeasurableSet.iUnion
    intro _
    apply MeasurableSet.iInter
    intro j
    split
    · exact measurableSet_le measurable_const hy
    · exact (measurableSet_le measurable_const hy).compl
  have hd : Pairwise (Disjoint on s) := by
    intro i j ne
    exact Set.disjoint_left.mpr (fun _ h1 h2 => ne (h1.symm.trans h2))
  have hc : (⋃ i,s i)=univ := eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨label x,rfl⟩)
  obtain ⟨X,H⟩ := partition_preserves_stop_panel P Y iy py s hs hd hc
  refine ⟨X,H 0 (fun _ => Or.inl (fun x _ => py x)),fun j => H (t j) ?_⟩
  intro i
  by_cases left : ∀ x∈s i, t j≤Y x
  · exact Or.inl left
  · right
    push_neg at left
    obtain ⟨x,hx,hlt⟩ := left
    intro y hy
    by_contra! hn
    have le : Y x≤Y y := le_of_lt (hlt.trans hn)
    have inc : below x ⊂ below y := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_,?_⟩
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans le⟩
      · intro eq
        have jy : j∈below y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hn⟩
        rw [←eq] at jy
        exact (not_le_of_gt hlt) (Finset.mem_filter.mp jy).2
    have hcard := Finset.card_lt_card inc
    have hxe : (below x).card=i.val := congrArg Fin.val hx
    have hye : (below y).card=i.val := congrArg Fin.val hy
    omega

#print axioms integral_stage_bounded_exact_panel
end
end OrderValue
