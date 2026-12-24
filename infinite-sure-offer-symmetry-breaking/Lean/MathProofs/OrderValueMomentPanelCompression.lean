import MathProofs.OrderValueMomentPanelPartition
namespace OrderValue
open MeasureTheory Filter Set Function Finset
noncomputable section
set_option maxHeartbeats 1500000
theorem integral_power_exact_linear_panel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω→ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (q:ℝ) (hq:0<q) (i2:Integrable (fun x=>Y x^(q+1)) P) (py : ∀ x, 0≤Y x)
    {k : ℕ} (t : Fin k→ℝ) :
    ∃ X : Law (k+1), panelPowerMoment X (q+1)≤(∫ x,Y x^(q+1) ∂P) ∧ mu X=integralStage P Y 0 ∧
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
    apply Set.eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨label x,rfl⟩
  obtain ⟨X,H,A⟩ := partition_preserves_power_panel P Y iy q hq i2 py s hs hd cover
  refine ⟨X,H,?_,?_⟩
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


theorem integral_power_exact_linear_panel_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω→ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (q:ℝ) (hq:0<q) (i2:Integrable (fun x=>Y x^(q+1)) P)
    (py : ∀ᵐ y ∂P,0≤Y y)
    {k : ℕ} (t : Fin k→ℝ) :
    ∃ X : Law (k+1), panelPowerMoment X (q+1)≤(∫ x,Y x^(q+1) ∂P) ∧ mu X=integralStage P Y 0 ∧
      ∀ j, stop X (t j)=integralStage P Y (t j) := by
  let Y' (y : Ω) := max (Y y) 0
  have E (u : ℝ) : integralStage P Y' u=integralStage P Y u := by
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [py] with y p
    change max (max (Y y) 0) u=max (Y y) u
    rw [max_eq_left p]
  have F:(fun x=>Y' x^(q+1))=ᵐ[P](fun x=>Y x^(q+1)):=by
    filter_upwards [py] with y p
    simp [Y',max_eq_left p]
  obtain ⟨X,S,M,H⟩ := integral_power_exact_linear_panel P Y'
    (hy.max measurable_const) (integrable_stage_max P iy 0) q hq (i2.congr F.symm) (fun y => le_max_right _ _) t
  exact ⟨X,S.trans_eq (integral_congr_ae F),M.trans (E _),fun j => (H j).trans (E _)⟩

#print axioms integral_power_exact_linear_panel
#print axioms integral_power_exact_linear_panel_ae
end
end OrderValue
