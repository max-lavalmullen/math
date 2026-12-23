import MathProofs.WassersteinCompactProbabilityEndpoint
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Agreement on a uniformly dense continuous test family identifies
finite measures; no harmonic source construction is involved. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [HasOuterApproxClosed X]

theorem finite_measure_continuous_map_integral (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun f : C(X,ℝ) ↦ ∫ z, f z ∂μ) := by
  apply (show LipschitzWith ⟨μ.real univ, ENNReal.toReal_nonneg⟩ _ from ?_).continuous
  refine LipschitzWith.of_dist_le_mul (fun f g ↦ ?_)
  have I (k : C(X,ℝ)) : Integrable (⇑k) μ :=
    k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (I f) (I g), dist_eq_norm]
  exact (norm_integral_le_of_norm_le_const
    (f := fun z ↦ f z - g z) (C := ‖f-g‖) (ae_of_all μ (fun z ↦ (f-g).norm_coe_le_norm z))).trans_eq
      (mul_comm _ _)

theorem finite_measure_eq_of_dense_tests (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Set C(X,ℝ)) (hd : Dense D)
    (h : ∀ f ∈ D, (∫ z, f z ∂μ) = ∫ z, f z ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ z, f.toContinuousMap z ∂μ) = ∫ z, f.toContinuousMap z ∂ν
  have den : DenseRange ((↑) : D → C(X,ℝ)) := by
    rw [DenseRange,Subtype.range_coe]
    exact hd
  apply isClosed_property (p := fun g : C(X,ℝ) ↦ (∫ z, g z ∂μ) = ∫ z, g z ∂ν) den
  · exact isClosed_eq (finite_measure_continuous_map_integral μ) (finite_measure_continuous_map_integral ν)
  · exact fun a ↦ h a a.property

#print axioms finite_measure_continuous_map_integral
#print axioms finite_measure_eq_of_dense_tests
end
end WassersteinHarmonicMapUniqueness
