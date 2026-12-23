import MathProofs.WassersteinNormalizedPatchBulk
import MathProofs.WassersteinMovingGraphReverseHolder

/-! Same-cap normalization with actual bulk volume and finite cap
doubling. The constant 4^(2-n) converts the Green bound from the outer
support cap, and K² converts its mass to that of the target cap. -/
open Set Metric MeasureTheory MeasureTheory.Measure
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1700000 in
theorem same_cap_weak_rellich_factor (hd : 2 ≤ d+1) {D : Set E}
    (Dm : MeasurableSet D) {u ψ : E → ℝ} (um : AEStronglyMeasurable u ((ℒ).restrict D))
    (ps : ContDiff ℝ 1 ψ) (μ : Measure E) [IsFiniteMeasure μ]
    {y : E} {r R M C L K S σ : ℝ} (r0 : 0 < r) (rR : 4*r < R)
    (M0 : 0 ≤ M) (C0 : 0 ≤ C) (K0 : 0 ≤ K) (S0 : 0 ≤ S) (σ0 : 0 ≤ σ)
    (doubling : ∀ s ∈ Ioo (0:ℝ) R, μ.real (closedBall y (2*s)) ≤ K*μ.real (closedBall y s))
    (supp : tsupport ψ ⊆ closedBall y (4*r))
    (ub : ∀ x ∈ D ∩ closedBall y (4*r), ‖u x‖ ≤
      M*(4*r)^(2-((d+1:ℕ):ℝ))*μ.real (closedBall y (4*r)))
    (db : ∀ x, ‖fderiv ℝ ψ x‖ ≤ C/r) (area : σ ≤ S*r^(((d+1:ℕ):ℝ)-1)) :
    let B := (1+L^2)*(12*(C/r))*(∫ x in D, (u x)^2*‖gradient ψ x‖^2 ∂ℒ)
    let A := ((1+L^2)*(12*C))*((ℒ).real (ball (0:E) 1)*4^(d+1)*C^2)
    let U := (M*4^(2-((d+1:ℕ):ℝ)))*K^2
    Real.sqrt B * Real.sqrt σ ≤ (Real.sqrt (A*S)*U)*μ.real (closedBall y r) := by
  dsimp only
  let n : ℕ := d+1
  let Q := μ.real (closedBall y r)
  let U := (M*4^(2-(n:ℝ)))*K^2
  let M' := U*r^(2-(n:ℝ))*Q
  have Q0 : 0 ≤ Q := measureReal_nonneg
  have U0 : 0 ≤ U := by dsimp [U]; positivity
  have M'0 : 0 ≤ M' := by dsimp [M']; positivity
  have hr₁ : r ∈ Ioo (0:ℝ) R := ⟨r0,by linarith⟩
  have hr₂ : 2*r ∈ Ioo (0:ℝ) R := ⟨by positivity,by linarith⟩
  have h : μ.real (closedBall y (4*r)) ≤ K^2*μ.real (closedBall y r) := by
    have h₂ := doubling (2*r) hr₂
    rw [show 2*(2*r) = 4*r by ring] at h₂
    exact (h₂.trans (mul_le_mul_of_nonneg_left (doubling r hr₁) K0)).trans_eq (by ring)
  have Bnd (x : E) (hx : x ∈ D ∩ closedBall y (4*r)) : ‖u x‖ ≤ M' := by
    refine (ub x hx).trans ?_
    have Cmul : 0 ≤ M*(4*r)^(2-(n:ℝ)) := by positivity
    have h' := mul_le_mul_of_nonneg_left h Cmul
    change M*(4*r)^(2-(n:ℝ))*μ.real (closedBall y (4*r)) ≤ _
    refine h'.trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) r0.le]
    change _ = (M*4^(2-(n:ℝ)))*K^2*r^(2-(n:ℝ))*Q
    rw [show μ.real (closedBall y r) = Q from rfl]
    ring
  obtain ⟨B0,A0,AB⟩ := normalized_weak_patch_bulk_integral hd Dm um ps r0 M'0 C0
    (L:=L) supp Bnd db
  apply normalized_projected_scale_bound (n:=n) r0 A0 S0 U0 Q0 (Real.sqrt_nonneg _) σ0 _ area
  rw [Real.sq_sqrt B0]
  exact AB

#print axioms same_cap_weak_rellich_factor
end
end WassersteinHarmonicMapUniqueness
