import MathProofs.OrderValueRareExactPanel
namespace OrderValue
open MeasureTheory Filter Set Function
noncomputable section

/-- Cutoff sets are nested in the value. Their cardinality therefore
identifies the entire pattern without enumerating all Boolean vectors. -/
theorem panel_count_identifies {k : ℕ} (t : Fin k→ℝ) {u v : ℝ}
    (h : (Finset.univ.filter fun j => t j≤u).card=
         (Finset.univ.filter fun j => t j≤v).card) :
    ∀ j, t j≤u ↔ t j≤v := by
  classical
  let A (x : ℝ) := Finset.univ.filter (fun j => t j≤x)
  have incl {x y : ℝ} (h : x≤y) : A x⊆A y := by
    intro j h1
    have H := (Finset.mem_filter.1 h1).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,H.trans h⟩
  have E : A u=A v := by
    rcases le_total u v with uv|vu
    · exact Finset.eq_of_subset_of_card_le (incl uv) (le_of_eq h.symm)
    · exact (Finset.eq_of_subset_of_card_le (incl vu) (le_of_eq h)).symm
  intro j
  have M (x : ℝ) : j∈A x ↔ t j≤x := by simp [A]
  rw [←M u,←M v,E]

/-- At most k+1 support values preserve a nonnegative integrable offer's
mean and all k prescribed stopping-stage evaluations, without assuming
the cutoffs are distinct or sorted. -/
theorem integral_stage_exact_linear_panel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω→ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ x, 0≤Y x)
    {k : ℕ} (t : Fin k→ℝ) :
    ∃ X : Law (k+1), mu X=integralStage P Y 0 ∧
      ∀ j, stop X (t j)=integralStage P Y (t j) := by
  classical
  let cut (x : Ω) : Finset (Fin k) := Finset.univ.filter (fun j => t j≤Y x)
  let count (x : Ω) : ℕ := (cut x).card
  let label (x : Ω) : Fin (k+1) := ⟨count x, by
    have H : (cut x).card≤(Finset.univ : Finset (Fin k)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simpa [count,cut] using Nat.lt_succ_of_le H⟩
  let s (i : Fin (k+1)) : Set Ω := {x | label x=i}
  have eqcount (x : Ω) : count x=∑ j : Fin k, if t j≤Y x then (1:ℕ) else 0 := by
    simp only [count,cut,Finset.card_filter]
  have countM : Measurable count := by
    have H (j : Fin k) : Measurable (fun x : Ω => if t j≤Y x then (1:ℕ) else 0) := by
      exact measurable_const.piecewise (measurableSet_le measurable_const hy) measurable_const
    have E : count=(fun x => ∑ j : Fin k, if t j≤Y x then (1:ℕ) else 0) := funext eqcount
    rw [E]
    exact Finset.measurable_sum _ (fun j _ => H j)
  have hs (i : Fin (k+1)) : MeasurableSet (s i) := by
    have E : s i={x | count x=i.val} := by
      ext x
      exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
    rw [E]
    change MeasurableSet (count ⁻¹' ({i.val} : Set ℕ))
    exact countM (measurableSet_singleton _)
  have hd : Pairwise (Disjoint on s) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x h1 h2
    exact ne (h1.symm.trans h2)
  have cover : (⋃ i,s i)=univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨label x,rfl⟩
  obtain ⟨X,A⟩ := partition_preserves_stop_panel P Y iy py s hs hd cover
  refine ⟨X,?_,?_⟩
  · rw [←stop_zero_eq]
    exact A 0 (fun i => Or.inl (fun x _ => py x))
  · intro j
    apply A (t j)
    intro i
    by_cases H : ∃ x∈s i,t j≤Y x
    · left
      obtain ⟨x,hx,hx'⟩ := H
      intro y hy'
      have E : count x=count y := congrArg Fin.val (hx.trans hy'.symm)
      exact (panel_count_identifies t E j).1 hx'
    · right
      intro x hx
      exact le_of_lt (lt_of_not_ge (fun h => H ⟨x,hx,h⟩))

#print axioms panel_count_identifies
#print axioms integral_stage_exact_linear_panel
end
end OrderValue
