import MathProofs.DecisionStoppingTimingMeasureCoupling
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
variable {X:Type*} [MeasurableSpace X]

theorem classifier_error_lower (a b:Measure X) (s:Set X):
    overlap a b≤a s+b sᶜ:=by
  unfold overlap
  rw [Measure.inf_apply MeasurableSet.univ]
  apply sInf_le
  exact ⟨s,by simp⟩

/-- Exact measurable Bayes classifier on an arbitrary measurable space.
No regular conditional distribution is required. -/
theorem classifier_attains (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]:
    ∃ s: Set X,MeasurableSet s ∧ a s+b sᶜ=overlap a b:=by
  let μ:=a+b
  let f:=a.rnDeriv μ
  let g:=b.rnDeriv μ
  let s: Set X:={x|f x≤g x}
  haveI MF:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have F:Measurable f:=Measure.measurable_rnDeriv _ _
  have G:Measurable g:=Measure.measurable_rnDeriv _ _
  have SM:MeasurableSet s:=measurableSet_le F G
  have A:μ.withDensity f=a:=Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have B:μ.withDensity g=b:=Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  let h: X→ℝ≥0∞:=fun x=>min (f x) (g x)
  let η:=μ.withDensity h
  have H:η≤a⊓b:=le_inf
    (by rw [←A];exact withDensity_mono (Eventually.of_forall fun x=>min_le_left _ _))
    (by rw [←B];exact withDensity_mono (Eventually.of_forall fun x=>min_le_right _ _))
  have L:η s=a s:=by
    rw [←A]
    unfold η
    rw [withDensity_apply _ SM,withDensity_apply _ SM]
    apply setLIntegral_congr_fun SM
    intro x X
    exact min_eq_left X
  have R:η sᶜ=b sᶜ:=by
    rw [←B]
    unfold η
    rw [withDensity_apply _ SM.compl,withDensity_apply _ SM.compl]
    apply setLIntegral_congr_fun SM.compl
    intro x X
    exact min_eq_right (le_of_not_ge X)
  refine ⟨s,SM,le_antisymm ?_ (classifier_error_lower a b s)⟩
  unfold overlap
  rw [←L,←R,measure_add_measure_compl SM]
  exact H _

theorem overlap_density (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]:
    a⊓b=(a+b).withDensity (fun x=>min (a.rnDeriv (a+b) x) (b.rnDeriv (a+b) x)):=by
  let μ:=a+b
  let f:=a.rnDeriv μ
  let g:=b.rnDeriv μ
  let s:Set X:={x|f x≤g x}
  haveI MF:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have F:Measurable f:=Measure.measurable_rnDeriv _ _
  have G:Measurable g:=Measure.measurable_rnDeriv _ _
  have SM:MeasurableSet s:=measurableSet_le F G
  have A:μ.withDensity f=a:=Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have B:μ.withDensity g=b:=Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  let h:X→ℝ≥0∞:=fun x=>min (f x) (g x)
  let η:=μ.withDensity h
  have H:η≤a⊓b:=le_inf
    (by rw [←A];exact withDensity_mono (Eventually.of_forall fun x=>min_le_left _ _))
    (by rw [←B];exact withDensity_mono (Eventually.of_forall fun x=>min_le_right _ _))
  apply le_antisymm _ H
  apply Measure.le_iff.mpr
  intro t TM
  have L:η (t∩s)=a (t∩s):=by
    rw [←A]
    unfold η
    rw [withDensity_apply _ (TM.inter SM),withDensity_apply _ (TM.inter SM)]
    apply setLIntegral_congr_fun (TM.inter SM)
    intro x X
    exact min_eq_left X.2
  have R:η (t\s)=b (t\s):=by
    rw [←B]
    unfold η
    rw [withDensity_apply _ (TM.diff SM),withDensity_apply _ (TM.diff SM)]
    apply setLIntegral_congr_fun (TM.diff SM)
    intro x X
    exact min_eq_right (le_of_not_ge X.2)
  calc
    _ = (a⊓b) (t∩s)+(a⊓b) (t\s) := (measure_inter_add_diff t SM).symm
    _ ≤ a (t∩s)+b (t\s):=add_le_add ((show a⊓b≤a from inf_le_left) _) ((show a⊓b≤b from inf_le_right) _)
    _ = _ := by rw [←L,←R,measure_inter_add_diff t SM]

#print axioms classifier_attains
#print axioms overlap_density
end
end DecisionStoppingTiming.MeasureCoupling
