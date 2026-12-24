import MathProofs.OrderValueStageExpressionCompression
import MathProofs.OrderValueGenericPanelLower

namespace OrderValue
open MeasureTheory
noncomputable section

theorem finite_stage_of_nonpos {n : ℕ} (X : Law n) {t : ℝ} (ht : t≤0) :
    stop X t=mu X := by
  unfold stop mu
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (ht.trans (X.xp i))]

theorem integral_stage_of_nonpos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω→ℝ) (px : ∀ᵐ x ∂P,0≤X x)
    {t : ℝ} (ht : t≤0) : integralStage P X t=integralStage P X 0 := by
  unfold integralStage
  apply integral_congr_ae
  filter_upwards [px] with x p
  rw [max_eq_left (ht.trans p),max_eq_left p]

/-- Nonpositive cutoffs do not constrain a nonnegative law beyond the
mean. The sharp upper bound therefore also applies to arbitrary real cutoffs. -/
theorem integral_stage_sharp_any_panel_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω→ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ᵐ y ∂P,0≤Y y)
    {k : ℕ} (t : Fin k→ℝ) :
    ∃ X : Law (sharpPanelSize k), mu X=integralStage P Y 0 ∧
      ∀ j, stop X (t j)=integralStage P Y (t j) := by
  obtain ⟨X,M,H⟩ := integral_stage_sharp_panel_ae P Y hy iy py
    (fun j => max (t j) 0) (fun _ => le_max_right _ _)
  refine ⟨X,M,?_⟩
  intro j
  rcases le_total (t j) 0 with h|h
  · rw [finite_stage_of_nonpos X h,integral_stage_of_nonpos P Y py h]; exact M
  · simpa only [max_eq_left h] using H j

namespace StageExpr

/-- Only distinct positive continuation thresholds impose additional
constraints once the mean of a nonnegative offer is fixed. -/
noncomputable def positivePanel {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n)
    (es : List (StageExpr n)) : List ℝ := by
  classical
  exact ((forestPanel F i es).toFinset.filter (fun t => 0<t)).toList

theorem mem_positivePanel {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n)
    (es : List (StageExpr n)) (t : ℝ) :
    t∈positivePanel F i es ↔ t∈forestPanel F i es ∧ 0<t := by
  classical
  simp [positivePanel]

end StageExpr

/-- Simultaneous compression of any finite expression forest into
at most ceil((k+2)/2) support values for each offer, where k counts
its distinct positive original continuation thresholds. All means and
all expression values are preserved exactly. -/
theorem integral_forest_exact_sharp_compression {n : ℕ}
    (Ω : Fin n→Type*) [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, Ω i→ℝ)
    (hx : ∀ i, Measurable (X i)) (ix : ∀ i, Integrable (X i) (P i))
    (px : ∀ i, ∀ᵐ x ∂P i, 0≤X i x) (es : List (StageExpr n)) :
    let F (i : Fin n) := integralStage (P i) (X i)
    let k (i : Fin n) := (StageExpr.positivePanel F i es).length
    ∃ Y : (i : Fin n)→Law (sharpPanelSize (k i)),
      (∀ i, mu (Y i)=F i 0) ∧
      (∀ e∈es, StageExpr.eval (fun i => stop (Y i)) e=StageExpr.eval F e) := by
  dsimp only
  let F (i : Fin n) := integralStage (P i) (X i)
  let t (i : Fin n) := StageExpr.positivePanel F i es
  choose Y M H using fun i => integral_stage_sharp_any_panel_ae (P i) (X i)
    (hx i) (ix i) (px i) (fun j : Fin (t i).length => (t i).get j)
  refine ⟨Y,M,?_⟩
  apply StageExpr.forest_eval_eq F (fun i => stop (Y i)) es
  intro i u hu
  rcases le_or_gt u 0 with h|h
  · rw [finite_stage_of_nonpos (Y i) h]
    change mu (Y i)=integralStage (P i) (X i) u
    rw [integral_stage_of_nonpos (P i) (X i) (px i) h]
    exact M i
  · have hm : u∈t i := (StageExpr.mem_positivePanel F i es u).2 ⟨hu,h⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.1 hm
    rw [←hj]
    exact H i j

#print axioms finite_stage_of_nonpos
#print axioms integral_stage_of_nonpos
#print axioms integral_stage_sharp_any_panel_ae
#print axioms StageExpr.mem_positivePanel
#print axioms integral_forest_exact_sharp_compression

end
end OrderValue
