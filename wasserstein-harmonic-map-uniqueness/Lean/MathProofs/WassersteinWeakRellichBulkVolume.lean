import MathProofs.WassersteinEuclideanDirichletGraph
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Cap scaling for the bulk side of the weak Rellich estimate. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1450000 in
theorem cutoff_bulk_bound_on_closed_cap {D : Set E} (Dm : MeasurableSet D)
    {u ψ : E → ℝ} (um : AEStronglyMeasurable u ((ℒ).restrict D))
    (ps : ContDiff ℝ 1 ψ) {y : E} {r M A : ℝ} (r0 : 0 < r)
    (M0 : 0 ≤ M) (A0 : 0 ≤ A)
    (supp : tsupport ψ ⊆ closedBall y (4*r))
    (ub : ∀ x ∈ D ∩ closedBall y (4*r), ‖u x‖ ≤ M)
    (db : ∀ x, ‖gradient ψ x‖ ≤ A/r) :
    (∫ x in D, (u x)^2*‖gradient ψ x‖^2 ∂ℒ) ≤
      (M^2*(A/r)^2)*((ℒ).real (closedBall y (4*r))) := by
  let B := closedBall y (4*r)
  have Bm : MeasurableSet B := isClosed_closedBall.measurableSet
  have Bd : (ℒ) B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have C0 : 0 ≤ M^2*(A/r)^2 := by positivity
  let f (x : E) := (u x)^2*‖gradient ψ x‖^2
  have gC : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (ps.continuous_fderiv le_rfl)
  have am : AEStronglyMeasurable f ((ℒ).restrict D) := by
    simpa only [f,pow_two] using (um.mul um).mul
      (gC.norm.aestronglyMeasurable.mul gC.norm.aestronglyMeasurable :
        AEStronglyMeasurable (fun x => ‖gradient ψ x‖ * ‖gradient ψ x‖) ((ℒ).restrict D))
  have F (x : E) (hx : x ∉ B) : f x = 0 := by
    have hg : gradient ψ x = 0 := by
      unfold gradient
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (supp h)),map_zero]
    simp [f,hg]
  have qi : Integrable (B.indicator (fun _ : E => M^2*(A/r)^2)) ((ℒ).restrict D) := by
    apply (integrable_indicator_iff Bm).mpr
    exact integrableOn_const
      (((Measure.restrict_le_self : (ℒ).restrict D ≤ ℒ) B).trans_lt Bd.lt_top).ne
  have bb : ∀ᵐ x ∂((ℒ).restrict D), f x ≤ B.indicator (fun _ : E => M^2*(A/r)^2) x := by
    filter_upwards [ae_restrict_mem Dm] with x hx
    by_cases h : x ∈ B
    · rw [indicator_of_mem h]
      have U := pow_le_pow_left₀ (norm_nonneg _) (ub x ⟨hx,h⟩) 2
      rw [Real.norm_eq_abs,sq_abs] at U
      exact mul_le_mul U (pow_le_pow_left₀ (norm_nonneg _) (db x) 2) (sq_nonneg _) (sq_nonneg _)
    · rw [indicator_of_notMem h,F x h]
  have i : Integrable f ((ℒ).restrict D) :=
    qi.mono' am (bb.mono fun x h => by rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))])
  refine (integral_mono_ae i qi bb).trans ?_
  rw [integral_indicator Bm, setIntegral_const, smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono Bd ((Measure.restrict_le_self : (ℒ).restrict D ≤ ℒ) B)) C0

/-- Actual dimensional scaling: derivative cutoff contributes r⁻². -/
theorem cutoff_bulk_cap_scale (hd : 2 ≤ d+1) {D : Set E} (Dm : MeasurableSet D)
    {u ψ : E → ℝ} (um : AEStronglyMeasurable u ((ℒ).restrict D))
    (ps : ContDiff ℝ 1 ψ) {y : E} {r M A : ℝ} (r0 : 0 < r)
    (M0 : 0 ≤ M) (A0 : 0 ≤ A)
    (supp : tsupport ψ ⊆ closedBall y (4*r))
    (ub : ∀ x ∈ D ∩ closedBall y (4*r), ‖u x‖ ≤ M)
    (db : ∀ x, ‖gradient ψ x‖ ≤ A/r) :
    (∫ x in D, (u x)^2*‖gradient ψ x‖^2 ∂ℒ) ≤
      (((ℒ).real (ball (0:E) 1))*4^(d+1)*A^2) * (M^2*r^(d+1-2)) := by
  have bound := cutoff_bulk_bound_on_closed_cap Dm um ps r0 M0 A0 supp ub db
  rw [addHaar_real_closedBall ℒ y (by positivity : 0 ≤ 4*r)] at bound
  rw [finrank_euclideanSpace, Fintype.card_fin] at bound
  apply bound.trans_eq
  have h : r^(d+1) = r^(d+1-2)*r^2 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [mul_pow,h]
  field_simp
  ring

#print axioms cutoff_bulk_bound_on_closed_cap
end
end WassersteinHarmonicMapUniqueness
