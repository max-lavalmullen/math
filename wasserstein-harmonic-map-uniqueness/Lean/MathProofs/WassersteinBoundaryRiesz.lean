import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-! Functional-analytic construction of a probability measure from a
normalized contractive Dirichlet evaluation. -/
open Set Filter MeasureTheory CompactlySupported CompactlySupportedContinuousMap
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_real_unital_contraction_positive
    (L : C(X,ℝ) →L[ℝ] ℝ) (hn : ‖L‖ ≤ 1) (h1 : L 1 = 1)
    {f : C(X,ℝ)} (hf : ∀ x, 0 ≤ f x) : 0 ≤ L f := by
  let M := ‖f‖
  let g : C(X,ℝ) := M • 1 - f
  have hm : 0 ≤ M := norm_nonneg _
  have b : ‖g‖ ≤ M := (ContinuousMap.norm_le g hm).mpr fun x ↦ by
    have ha : f x ≤ M := (le_abs_self _).trans (f.norm_coe_le_norm x)
    change ‖M * (1:ℝ) - f x‖ ≤ M
    rw [mul_one, Real.norm_of_nonneg (sub_nonneg.mpr ha)]
    linarith [hf x]
  have nb : ‖L g‖ ≤ M := (L.le_opNorm g).trans
    (by simpa using mul_le_mul hn b (norm_nonneg g) zero_le_one)
  have n : L g = M - L f := by simp [g,h1]
  have j : L g ≤ M := (le_abs_self _).trans nb
  rw [n] at j
  linarith

theorem boundary_probability_of_unital_contraction
    (L : C(X,ℝ) →L[ℝ] ℝ) (hn : ‖L‖ ≤ 1) (h1 : L 1 = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ f : C(X,ℝ), (∫ x, f x ∂μ) = L f := by
  let T : C_c(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ L f.toContinuousMap
      map_add' := by intro f g; exact L.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := by intro t f; exact L.map_smulₛₗ t f.toContinuousMap }
  have hp : ∀ f, 0 ≤ f → 0 ≤ T f := by
    intro f hf
    exact continuous_real_unital_contraction_positive L hn h1 (fun x ↦ hf x)
  let μ := RealRMK.rieszMeasure hp
  have rep (f : C(X,ℝ)) : (∫ x, f x ∂μ) = L f :=
    RealRMK.integral_rieszMeasure hp (CompactlySupportedContinuousMap.ContinuousMap.liftCompactlySupported f)
  have mass := rep (1 : C(X,ℝ))
  have one : (μ univ).toReal = 1 := by
    simpa [h1, integral_const, measureReal_def] using mass
  exact ⟨μ,⟨(ENNReal.toReal_eq_one_iff _).mp one⟩,rep⟩

theorem boundary_probability_of_dense_trace_contraction
    (D : Submodule ℝ C(X,ℝ)) (dense : Dense (D : Set C(X,ℝ))) (one : (1 : C(X,ℝ)) ∈ D)
    (T : D →L[ℝ] ℝ) (ht : ‖T‖ ≤ 1) (h1 : T ⟨1,one⟩ = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ f : D, (∫ x, f.val x ∂μ) = T f := by
  let e := D.subtypeL
  have ih : Isometry e := isometry_subtype_coe
  have den : DenseRange e := by
    change Dense (range ((↑) : D → C(X,ℝ)))
    rw [Subtype.range_coe]
    exact dense
  let L := T.extend e den ih.isUniformInducing
  have eq (f : D) : L f.val = T f := ContinuousLinearMap.extend_eq T e den ih.isUniformInducing f
  have norm : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound L zero_le_one
    apply isClosed_property (p := fun x ↦ ‖L x‖ ≤ 1 * ‖x‖) den
    · exact isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)
    · intro x
      rw [show e x = x.val from rfl, eq]
      exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg x))
  obtain ⟨μ,hμ,H⟩ := boundary_probability_of_unital_contraction L norm ((eq ⟨1,one⟩).trans h1)
  exact ⟨μ,hμ,fun f ↦ (H f.val).trans (eq f)⟩

#print axioms continuous_real_unital_contraction_positive
#print axioms boundary_probability_of_unital_contraction
#print axioms boundary_probability_of_dense_trace_contraction
end
end WassersteinHarmonicMapUniqueness
