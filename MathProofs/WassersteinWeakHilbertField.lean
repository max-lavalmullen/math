import MathProofs.WassersteinWeakTestDual
import MathProofs.WassersteinHilbertMinimizer

/-! Continuous affine realization of every original weak equation on the
Hilbert space of all source-by-target kinetic coordinates. -/
open MeasureTheory Set
open scoped ContDiff ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}

abbrev HilbertField (ρ : Measure (Phase d q)) :=
  PiLp 2 (fun _ : Fin d × Fin q ↦ Lp ℝ 2 ρ)

structure WeakTest (Ω : Set (Coord d)) (q : ℕ) where
  i : Fin d
  ψ : Phase d q → ℝ
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  in_source : tsupport ψ ⊆ Ω ×ˢ univ

def weakFieldOperator {Ω : Set (Coord d)} (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (t : WeakTest Ω q) : HilbertField ρ →L[ℝ] ℝ :=
  ∑ j : Fin q, (directionalTestFunctional ρ t.ψ t.smooth t.compact (0, Pi.single j 1)).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin q ↦ Lp ℝ 2 ρ) (t.i,j))

def weakFieldRhs {Ω : Set (Coord d)} (ρ : Measure (Phase d q)) (t : WeakTest Ω q) : ℝ :=
  -(∫ z, fderiv ℝ t.ψ z (Pi.single t.i 1, 0) ∂ρ)

theorem directional_test_times_L2_integrable (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (ψ : Phase d q → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (e : Phase d q)
    (v : Lp ℝ 2 ρ) : Integrable (fun z ↦ fderiv ℝ ψ z e * v z) ρ := by
  let g := (directionalTest_memLp ρ ψ hs hc e).toLp fun z ↦ fderiv ℝ ψ z e
  have h := L2.integrable_inner (𝕜 := ℝ) g v
  refine h.congr ?_
  filter_upwards [(directionalTest_memLp ρ ψ hs hc e).coeFn_toLp] with z hz
  change g z = _ at hz
  rw [hz]
  exact mul_comm _ _

theorem apply_target_fderiv_as_coordinate_sum (ψ : Phase d q → ℝ) (z : Phase d q)
    (v : Coord q) :
    fderiv ℝ ψ z (0, v) = ∑ j : Fin q, fderiv ℝ ψ z (0, Pi.single j 1) * v j := by
  classical
  let L : Coord q →ₗ[ℝ] ℝ :=
    (fderiv ℝ ψ z).toLinearMap.comp (LinearMap.inr ℝ (Coord d) (Coord q))
  change L v = _
  have hv : v = ∑ j : Fin q, v j • (Pi.single j 1 : Coord q) := by
    simp only [← Pi.single_smul',smul_eq_mul,mul_one,Finset.univ_sum_single]
  conv_lhs => rw [hv]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact mul_comm _ _

theorem weakFieldOperator_apply {Ω : Set (Coord d)} (ρ : Measure (Phase d q))
    [IsFiniteMeasure ρ] (t : WeakTest Ω q) (v : HilbertField ρ) :
    weakFieldOperator ρ t v = ∫ z, fderiv ℝ t.ψ z (0, fun j ↦ v (t.i,j) z) ∂ρ := by
  rw [weakFieldOperator, ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.comp_apply,PiLp.proj_apply,directionalTestFunctional_apply]
  rw [show (fun z ↦ fderiv ℝ t.ψ z (0, fun j ↦ v (t.i,j) z)) =
      (fun z ↦ ∑ j : Fin q, fderiv ℝ t.ψ z (0, Pi.single j 1) * v (t.i,j) z) from
    funext (fun z ↦ apply_target_fderiv_as_coordinate_sum _ _ _)]
  rw [integral_finset_sum _ (fun j _ ↦ directional_test_times_L2_integrable ρ
    t.ψ t.smooth t.compact (0, Pi.single j 1) (v (t.i,j)))]

theorem weakFieldEquation_iff {Ω : Set (Coord d)} (ρ : Measure (Phase d q))
    [IsFiniteMeasure ρ] (t : WeakTest Ω q) (v : HilbertField ρ) :
    weakFieldOperator ρ t v = weakFieldRhs ρ t ↔
      (∫ z, fderiv ℝ t.ψ z (Pi.single t.i 1, 0) +
        fderiv ℝ t.ψ z (0, fun j ↦ v (t.i,j) z) ∂ρ) = 0 := by
  have hx : Integrable (fun z ↦ fderiv ℝ t.ψ z (Pi.single t.i 1, 0)) ρ :=
    (directionalTest_memLp ρ t.ψ t.smooth t.compact (Pi.single t.i 1, 0)).integrable (by norm_num)
  have hy : Integrable (fun z ↦ fderiv ℝ t.ψ z (0, fun j ↦ v (t.i,j) z)) ρ := by
    rw [show (fun z ↦ fderiv ℝ t.ψ z (0, fun j ↦ v (t.i,j) z)) =
        (fun z ↦ ∑ j : Fin q, fderiv ℝ t.ψ z (0, Pi.single j 1) * v (t.i,j) z) from
      funext (fun z ↦ apply_target_fderiv_as_coordinate_sum _ _ _)]
    exact integrable_finset_sum _ (fun j _ ↦ directional_test_times_L2_integrable ρ
      t.ψ t.smooth t.compact (0, Pi.single j 1) (v (t.i,j)))
  rw [weakFieldOperator_apply, weakFieldRhs, integral_add hx hy]
  constructor <;> intro h <;> linarith

theorem weakHilbertField_has_unique_minimum {Ω : Set (Coord d)}
    (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (h : (affineTests (weakFieldOperator (Ω := Ω) ρ) (weakFieldRhs ρ)).Nonempty) :
    ∃! v : HilbertField ρ, v ∈ affineTests (weakFieldOperator (Ω := Ω) ρ) (weakFieldRhs ρ) ∧
      ∀ w ∈ affineTests (weakFieldOperator (Ω := Ω) ρ) (weakFieldRhs ρ),
        (1/2 : ℝ) * ‖v‖ ^ 2 ≤ (1/2 : ℝ) * ‖w‖ ^ 2 :=
  affineTests_unique_minimal_energy _ _ h

#print axioms weakFieldEquation_iff
#print axioms weakHilbertField_has_unique_minimum
end
end WassersteinHarmonicMapUniqueness
