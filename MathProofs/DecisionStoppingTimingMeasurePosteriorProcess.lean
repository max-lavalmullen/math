import MathProofs.DecisionStoppingTimingMeasureProjection
import MathProofs.DecisionStoppingTimingMeasureMean
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal
noncomputable section
universe u
variable {X:Type*} [mX:MeasurableSpace X] {A:ℕ→Type u} [∀ k,MeasurableSpace (A k)]

/-- Actual posterior certainty process of a sequence of nested measurable
projections from one joint state-split law. -/
theorem posterior_process (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (T:(a+b) univ=1) (f:∀ k,X→A k) (FM:∀ k,Measurable (f k))
    (F:Filtration ℕ mX) (FE:∀ k,F k=MeasurableSpace.comap (f k) inferInstance):
    ∃ Z:ℕ→X→ℝ,Submartingale Z F (a+b) ∧
      (∀ k,∀ᵐ x ∂(a+b),0≤Z k x ∧ Z k x≤1) ∧
      (∀ k,Z k=ᵐ[a+b] (posteriorCertainty (a.map (f k)) (b.map (f k)) ∘ f k)) ∧
      (∀ k,(∫ x,Z k x ∂(a+b))=1-2*(overlap (a.map (f k)) (b.map (f k))).toReal):=by
  let μ:=a+b
  let M:ℕ→X→ℝ:=fun k=>μ[posteriorSign a b|F k]
  let Z:ℕ→X→ℝ:=fun k x=>|M k x|
  have MM:Martingale M F μ:=martingale_condExp (posteriorSign a b) F μ
  have MS:Submartingale M F μ:=MM.submartingale
  have MN:Submartingale (-M) F μ:=MM.neg.submartingale
  have SM:Submartingale Z F μ:=by
    have E:Z=M⊔(-M):=by funext k x;exact abs_eq_max_neg
    rw [E]
    exact MS.sup MN
  have E (k:ℕ):Z k=ᵐ[μ] (posteriorCertainty (a.map (f k)) (b.map (f k)) ∘ f k):=by
    have Q:=posteriorSign_projection a b (f k) (FM k)
    rw [←FE k] at Q
    filter_upwards [Q] with x H
    change |M k x|=|posteriorSign (a.map (f k)) (b.map (f k)) (f k x)|
    exact congrArg abs H.symm
  refine ⟨Z,SM,?_,E,?_⟩
  · intro k
    have B:=posteriorCertainty_bounds (a.map (f k)) (b.map (f k))
    rw [←Measure.map_add _ _ (FM k)] at B
    filter_upwards [E k,ae_of_ae_map (FM k).aemeasurable B] with x H I
    rw [H]
    exact I
  · intro k
    have A:Measurable (posteriorCertainty (a.map (f k)) (b.map (f k))) :=
      (posteriorSign_measurable _ _).abs
    rw [integral_congr_ae (E k)]
    simp only [Function.comp_apply]
    rw [←integral_map (FM k).aemeasurable A.aestronglyMeasurable,Measure.map_add _ _ (FM k)]
    apply posteriorCertainty_mean
    rw [←Measure.map_add _ _ (FM k),measure_map_mass _ _ (FM k)]
    exact T
#print axioms posterior_process
end
end DecisionStoppingTiming.MeasureCoupling
