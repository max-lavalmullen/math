import MathProofs.DecisionStoppingTimingMeasureCertainty
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem posteriorSign_integrable (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]:
    Integrable (posteriorSign a b) (a+b):=by
  exact Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv

theorem posteriorSign_setIntegral (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] (s:Set X):
    (∫ x in s,posteriorSign a b x ∂(a+b))=a.real s-b.real s:=by
  unfold posteriorSign
  rw [integral_sub Measure.integrable_toReal_rnDeriv.integrableOn Measure.integrable_toReal_rnDeriv.integrableOn,
    Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)),
    Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))]

/-- Pushforward posterior sign is exactly the conditional expectation
of the original posterior sign given the measurable projection.
Arbitrary measurable spaces, not only standard Borel. -/
theorem posteriorSign_projection (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (f:X→Y) (F:Measurable f):
    (posteriorSign (a.map f) (b.map f) ∘ f)=ᵐ[a+b]
      (a+b)[posteriorSign a b | MeasurableSpace.comap f (inferInstance:MeasurableSpace Y)]:=by
  have H:MeasurableSpace.comap f (inferInstance:MeasurableSpace Y)≤(inferInstance:MeasurableSpace X):=by
    intro s HS
    obtain ⟨t,HT,rfl⟩:=MeasurableSpace.measurableSet_comap.mp HS
    exact F HT
  have A:Integrable (posteriorSign (a.map f) (b.map f)) ((a+b).map f):=by
    rw [Measure.map_add _ _ F]
    exact posteriorSign_integrable _ _
  have I:Integrable (posteriorSign (a.map f) (b.map f) ∘ f) (a+b):=A.comp_measurable F
  apply ae_eq_condExp_of_forall_setIntegral_eq H (posteriorSign_integrable a b)
  · intro s _ _;exact I.integrableOn
  · intro s SM _
    obtain ⟨t,TM,TE⟩:=MeasurableSpace.measurableSet_comap.mp SM
    simp only [Function.comp_apply]
    rw [←TE,←setIntegral_map TM A.aestronglyMeasurable F.aemeasurable,Measure.map_add _ _ F,
      posteriorSign_setIntegral,posteriorSign_setIntegral]
    simp [measureReal_def,Measure.map_apply F TM]
  · apply StronglyMeasurable.aestronglyMeasurable
    apply Measurable.stronglyMeasurable
    exact (posteriorSign_measurable (a.map f) (b.map f)).comp (show @Measurable X Y
      (MeasurableSpace.comap f (inferInstance:MeasurableSpace Y)) _ f from fun t HT=>⟨t,HT,rfl⟩)

#print axioms posteriorSign_setIntegral
#print axioms posteriorSign_projection
end
end DecisionStoppingTiming.MeasureCoupling
