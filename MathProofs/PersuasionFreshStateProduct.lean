import MathProofs.PersuasionUnknownRelevantPointwiseRegret
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! A concrete i.i.d. realization for each finite prior. The public
theorem therefore needs no extra hypotheses about constructing a
probability space for the sender's fresh observations. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def finiteStatePMF (μ : I → ℝ) (hμ : ∀ i,0≤μ i) (hμ1 : ∑ i,μ i=1) : PMF I :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (μ i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hμ i),hμ1,ENNReal.ofReal_one])

def freshStateProduct (μ : I → ℝ) (hμ : ∀ i,0≤μ i) (hμ1 : ∑ i,μ i=1) : Measure (ℕ → I) :=
  Measure.infinitePi (fun _ ↦ (finiteStatePMF μ hμ hμ1).toMeasure)

instance (μ : I → ℝ) (hμ : ∀ i,0≤μ i) (hμ1 : ∑ i,μ i=1) :
    IsProbabilityMeasure (freshStateProduct μ hμ hμ1) := by
  unfold freshStateProduct
  infer_instance

theorem freshStateProduct_law (μ : I → ℝ) (hμ : ∀ i,0≤μ i) (hμ1 : ∑ i,μ i=1)
    (t : ℕ) (i : I) : (freshStateProduct μ hμ hμ1).real {ω | ω t=i}=μ i := by
  let p := finiteStatePMF μ hμ hμ1
  change (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure).real ((fun ω : ℕ → I ↦ ω t) ⁻¹' {i})=_
  have H := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ p.toMeasure) t).measure_preimage
    (measurableSet_singleton i).nullMeasurableSet
  rw [Measure.real,H,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  simp [p,finiteStatePMF,ENNReal.toReal_ofReal (hμ i)]

theorem freshStateProduct_independent (μ : I → ℝ) (hμ : ∀ i,0≤μ i) (hμ1 : ∑ i,μ i=1) :
    iIndepFun (fun t (ω : ℕ → I) ↦ ω t) (freshStateProduct μ hμ hμ1) := by
  exact iIndepFun_infinitePi (μ := fun _ : ℕ ↦ (finiteStatePMF μ hμ hμ1).toMeasure) (X := fun _ : ℕ ↦ (id : I → I)) (fun _ ↦ measurable_id)

#print axioms freshStateProduct_law
#print axioms freshStateProduct_independent
end
end JointPriorBiasPersuasion
