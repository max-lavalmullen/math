import MathProofs.PersuasionMeasurableDirect
import Mathlib.MeasureTheory.Measure.Dirac

/-! Realize a positive strict direct recommendation matrix as an actual
finite signal measure. At each observed atom the Radon–Nikodym likelihood
vector is a positive scalar multiple of the corresponding column. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

def directRecommendationLaw (x : A → I → ℝ) (i : I) : Measure A :=
  ∑ a, ENNReal.ofReal (x a i) • Measure.dirac a

theorem directRecommendationLaw_probability (x : A → I → ℝ) (hx : DirectRows x) (i : I) :
    IsProbabilityMeasure (directRecommendationLaw x i) := by
  constructor
  rw [directRecommendationLaw,Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hx.1 a i),hx.2 i,ENNReal.ofReal_one]

theorem directRecommendationLaw_apply_singleton (x : A → I → ℝ) (i : I) (a : A) :
    directRecommendationLaw x i {a}=ENNReal.ofReal (x a i) := by
  classical
  rw [directRecommendationLaw,Measure.finset_sum_apply,Finset.sum_eq_single a]
  · simp [Measure.smul_apply]
  · intro b _ hba
    simp [Measure.smul_apply,Measure.dirac_apply,hba]
  · simp

theorem directRecommendation_aggregate_eq (x : A → I → ℝ) (hx : DirectRows x) :
    aggregatedSignals (directRecommendationLaw x) id=x := by
  funext a i
  have h : {b : A | id b=a} = {a} := rfl
  change ((directRecommendationLaw x i) {b : A | id b=a}).toReal=x a i
  rw [h,directRecommendationLaw_apply_singleton,ENNReal.toReal_ofReal (hx.1 a i)]

theorem directRecommendation_exact_density [Nonempty I] (x : A → I → ℝ)
    (hx : DirectRows x) (hpos : ∀ a i, 0<x a i) (a : A) :
    signalDensities (directRecommendationLaw x) a=
      (columnTotal (x a))⁻¹ • x a := by
  let K := directRecommendationLaw x
  let ν := signalReference K
  letI (i : I) : IsProbabilityMeasure (K i) := directRecommendationLaw_probability x hx i
  letI : IsFiniteMeasure ν := by dsimp [ν,signalReference]; infer_instance
  have hm : 0<columnTotal (x a) := Finset.sum_pos (fun i _ ↦ hpos a i) Finset.univ_nonempty
  have hν : ν.real {a}=columnTotal (x a) := by
    change (signalReference K {a}).toReal=∑ i,x a i
    unfold signalReference
    rw [Measure.finset_sum_apply,ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (K i) {a})]
    apply Finset.sum_congr rfl
    intro i _
    rw [show K i {a}=ENNReal.ofReal (x a i) from directRecommendationLaw_apply_singleton x i a,
      ENNReal.toReal_ofReal (hx.1 a i)]
  funext i
  have hi := Measure.setIntegral_toReal_rnDeriv (signalReference_dominates K i).absolutelyContinuous {(a:A)}
  change (∫ y in {a}, ((K i).rnDeriv ν y).toReal ∂ν)=(K i).real {a} at hi
  rw [Measure.restrict_singleton,integral_smul_measure,integral_dirac,smul_eq_mul] at hi
  change ν.real {a}*signalDensities K a i=(K i {a}).toReal at hi
  rw [hν,show K i {a}=ENNReal.ofReal (x a i) from directRecommendationLaw_apply_singleton x i a,
    ENNReal.toReal_ofReal (hx.1 a i)] at hi
  change signalDensities K a i=(columnTotal (x a))⁻¹*x a i
  rw [← div_eq_inv_mul]
  exact (eq_div_iff hm.ne').2 (by rwa [mul_comm])

theorem strict_direct_recommendations_genuinely_implemented [Nonempty I]
    (x : A → I → ℝ) (hx : DirectRows x) (hpos : ∀ a i, 0<x a i)
    (μ : I → ℝ) (α : ℝ) (u s : A → I → ℝ)
    (hwin : ∀ a, strictlyWins μ α u a (x a)) :
    (∀ a, strictlyWins μ α u a (signalDensities (directRecommendationLaw x) a)) ∧
      (∑ i, μ i*(∫ a,s a i ∂directRecommendationLaw x i)) =
        ∑ i, μ i*(∑ a,x a i*s a i) := by
  refine ⟨fun a ↦ ?_,?_⟩
  · rw [directRecommendation_exact_density x hx hpos a]
    apply (strictlyWins_smul μ (x a) α _ u a (inv_pos.mpr ?_)).2 (hwin a)
    exact Finset.sum_pos (fun i _ ↦ hpos a i) Finset.univ_nonempty
  · letI (i : I) : IsProbabilityMeasure (directRecommendationLaw x i) :=
      directRecommendationLaw_probability x hx i
    have H := aggregatedSignals_preserves_sender_payoff (directRecommendationLaw x) id
      (fun a ↦ measurableSet_singleton a) μ s
    rwa [directRecommendation_aggregate_eq x hx] at H

#print axioms directRecommendationLaw_probability
#print axioms directRecommendation_exact_density
#print axioms strict_direct_recommendations_genuinely_implemented

end
end JointPriorBiasPersuasion
