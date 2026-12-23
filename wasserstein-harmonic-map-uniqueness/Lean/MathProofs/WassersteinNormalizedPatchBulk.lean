import MathProofs.WassersteinWeakRellichBulkVolume

/-! The actual weak Green bulk integral with the two nested cutoff
derivative bounds scales like the Rellich quantity, uniformly in the
smooth graph's second derivatives. -/
open Set Metric MeasureTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1500000 in
theorem normalized_weak_patch_bulk_integral (hd : 2 ≤ d+1) {D : Set E}
    (Dm : MeasurableSet D) {u ψ : E → ℝ}
    (um : AEStronglyMeasurable u ((ℒ).restrict D))
    (ps : ContDiff ℝ 1 ψ) {y : E} {r M C L : ℝ}
    (r0 : 0 < r) (M0 : 0 ≤ M) (C0 : 0 ≤ C)
    (supp : tsupport ψ ⊆ closedBall y (4*r))
    (ub : ∀ x ∈ D ∩ closedBall y (4*r), ‖u x‖ ≤ M)
    (db : ∀ x, ‖fderiv ℝ ψ x‖ ≤ C/r) :
    let B := (1+L^2)*(12*(C/r))*(∫ x in D, (u x)^2*‖gradient ψ x‖^2 ∂ℒ)
    let A := ((1+L^2)*(12*C))*((ℒ).real (ball (0:E) 1)*4^(d+1)*C^2)
    0 ≤ B ∧ 0 ≤ A ∧ B ≤ A*(M^2*((r⁻¹)^3*r^(d+1))) := by
  dsimp only
  have db' (x : E) : ‖gradient ψ x‖ ≤ C/r := by
    change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ψ x)‖ ≤ C/r
    rw [LinearIsometryEquiv.norm_map]
    exact db x
  have h := cutoff_bulk_cap_scale hd Dm um ps r0 M0 C0 supp ub db'
  have Cn : 0 ≤ C/r := div_nonneg C0 r0.le
  have f0 : 0 ≤ (1+L^2)*(12*(C/r)) := by positivity
  refine ⟨mul_nonneg f0 (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))),
    by positivity,(mul_le_mul_of_nonneg_left h f0).trans_eq ?_⟩
  have p : r^(d+1) = r^(d+1-2)*r^2 := by
    rw [← pow_add,Nat.sub_add_cancel hd]
  rw [p,div_eq_mul_inv]
  field_simp
  ring

#print axioms normalized_weak_patch_bulk_integral
end
end WassersteinHarmonicMapUniqueness
