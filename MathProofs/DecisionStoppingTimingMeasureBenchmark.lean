import MathProofs.DecisionStoppingTimingMeasureBayes
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set
open scoped MeasureTheory ENNReal
noncomputable section
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Decision rule chooses state 1 on s and state 0 on the complement. -/
theorem classifier_correct_mass (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (T:(a+b) univ=1) (s:Set X) (SM:MeasurableSet s):
    (a.real sᶜ+b.real s)+(a.real s+b.real sᶜ)=1:=by
  have A: a.real s+a.real sᶜ=a.real univ:=by
    unfold Measure.real
    rw [←ENNReal.toReal_add (measure_ne_top a _) (measure_ne_top a _),measure_add_measure_compl SM]
  have B: b.real s+b.real sᶜ=b.real univ:=by
    unfold Measure.real
    rw [←ENNReal.toReal_add (measure_ne_top b _) (measure_ne_top b _),measure_add_measure_compl SM]
  have E:a.real univ+b.real univ=1:=by
    unfold Measure.real
    rw [←ENNReal.toReal_add (measure_ne_top a _) (measure_ne_top b _),←Measure.add_apply,T,ENNReal.toReal_one]
  linarith only [A,B,E]

/-- A measurable decision rule for a source realizes one minus overlap
under every trajectory law having the given state-conditional marginals. -/
theorem classifier_source_attained (a₀ a₁:Measure Y) [IsFiniteMeasure a₀] [IsFiniteMeasure a₁]
    (T:(a₀+a₁) univ=1):
    ∃ s:Set Y,MeasurableSet s ∧
      ∀ (j₀ j₁:Measure X) (f:X→Y),Measurable f→j₀.map f=a₀→ j₁.map f=a₁ →
      (∫ x,(f ⁻¹' sᶜ).indicator (fun _=>(1:ℝ)) x ∂j₀)+
        (∫ x,(f ⁻¹' s).indicator (fun _=>(1:ℝ)) x ∂j₁)=1-(overlap a₀ a₁).toReal:=by
  obtain ⟨s,SM,E⟩:=classifier_attains a₀ a₁
  refine ⟨s,SM,?_⟩
  intro j₀ j₁ f F J₀ J₁
  change (∫ x,(f ⁻¹' sᶜ).indicator (1:X→ℝ) x ∂j₀)+(∫ x,(f ⁻¹' s).indicator (1:X→ℝ) x ∂j₁)=_
  rw [integral_indicator_one (F SM.compl),integral_indicator_one (F SM)]
  have Q₀:j₀.real (f⁻¹' sᶜ)=a₀.real sᶜ:=by unfold Measure.real;rw [←Measure.map_apply F SM.compl,J₀]
  have Q₁:j₁.real (f⁻¹' s)=a₁.real s:=by unfold Measure.real;rw [←Measure.map_apply F SM,J₁]
  rw [Q₀,Q₁]
  have ERR:a₀.real s+a₁.real sᶜ=(overlap a₀ a₁).toReal:=by
    unfold Measure.real
    rw [←ENNReal.toReal_add (measure_ne_top a₀ _) (measure_ne_top a₁ _),E]
  linarith only [classifier_correct_mass a₀ a₁ T s SM,ERR]

#print axioms classifier_correct_mass
#print axioms classifier_source_attained
end
end DecisionStoppingTiming.MeasureCoupling
