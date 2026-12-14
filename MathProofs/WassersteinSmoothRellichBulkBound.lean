import MathProofs.WassersteinRellichCaccioppoli
import MathProofs.WassersteinSmoothProjectedGreenFlux

/-! Combining nested cutoffs produces the quantitative bulk-to-boundary
estimate. The smooth Green density against projected measure is
controlled pointwise by its gradient and the chart slope. -/
open Set Filter Metric MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1800000 in
theorem smooth_epigraph_rellich_caccioppoli (i : Fin (d+1))
    {g : X → ℝ} {u χ ψ : E → ℝ} (gs : ContDiff ℝ 2 g) (us : ContDiff ℝ 2 u)
    (χs : ContDiff ℝ 1 χ) (χc : HasCompactSupport χ)
    (ψs : ContDiff ℝ 1 ψ) (ψc : HasCompactSupport ψ)
    (zero_graph : ∀ y : X, u (rellichGraphPoint i g y) = 0)
    (χharm : ∀ z ∈ rellichSmoothEpigraph i g ∩ tsupport χ, Δ u z = 0)
    (ψharm : ∀ z ∈ rellichSmoothEpigraph i g ∩ tsupport ψ, Δ u z = 0)
    {C : ℝ} (C0 : 0 ≤ C) (nested : ∀ z : E, ‖fderiv ℝ χ z‖ ≤ C*ψ z^2) :
    (∫ x : X, χ (rellichGraphPoint i g x)*‖gradient u (rellichGraphPoint i g x)‖^2) ≤
      (12*C)*(∫ z in rellichSmoothEpigraph i g, u z^2*‖fderiv ℝ ψ z‖^2 ∂ℒ) := by
  let D := rellichSmoothEpigraph i g
  let a (z : E) := 3*‖fderiv ℝ χ z‖*‖gradient u z‖^2
  let b (z : E) := (3*C)*(ψ z^2*‖gradient u z‖^2)
  have gu := (sourceGradient_contDiff_one us).continuous
  have aI : Integrable a ℒ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.mul (χs.continuous_fderiv le_rfl).norm).mul (gu.norm.pow 2)
    · have s : HasCompactSupport (fun z : E ↦ ‖fderiv ℝ χ z‖) :=
        (χc.fderiv ℝ).comp_left (g:=norm) norm_zero
      exact s.mul_left.mul_right
  have bI : Integrable b ℒ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul ((ψs.continuous.pow 2).mul (gu.norm.pow 2))
    · simp only [b,pow_two]
      have s : HasCompactSupport (fun z ↦ ψ z*ψ z) := ψc.mul_right
      exact s.mul_right.mul_left
  have iAB : (∫ z in D, a z ∂ℒ) ≤ ∫ z in D, b z ∂ℒ := by
    apply integral_mono aI.integrableOn bI.integrableOn
    intro z
    unfold a b
    calc
      _ ≤ (3*(C*ψ z^2))*‖gradient u z‖^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nested z) (by norm_num)) (sq_nonneg _)
      _ = _ := by ring
  have I := (rellich_smooth_epigraph_gradient_square_estimate i gs us χs χc zero_graph χharm).trans iAB
  unfold b at I
  rw [integral_const_mul] at I
  refine I.trans ((mul_le_mul_of_nonneg_left (caccioppoli_smooth_epigraph i gs us ψs ψc zero_graph ψharm)
    (mul_nonneg (by norm_num) C0)).trans_eq ?_)
  ring

theorem rellichGraphOutward_inner_sq_le (i : Fin (d+1)) {g : X → ℝ} (x : X) (w : E)
    {L : ℝ} (L0 : 0 ≤ L) (slope : ‖gradient g x‖ ≤ L) :
    (inner ℝ w (rellichGraphOutward i g x))^2 ≤ (1+L^2)*‖w‖^2 := by
  have U := rellichVerticalSplit_inner i (gradient g x,-1) (gradient g x,-1)
  change inner ℝ (rellichGraphOutward i g x) (rellichGraphOutward i g x) =
    inner ℝ (gradient g x) (gradient g x) + (-1:ℝ)*(-1) at U
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at U
  have h := norm_inner_le_norm (𝕜:=ℝ) w (rellichGraphOutward i g x)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,U] at hsq
  have b := pow_le_pow_left₀ (norm_nonneg _) slope 2
  exact hsq.trans (by
    rw [mul_comm ((1:ℝ)+L^2)]
    apply mul_le_mul_of_nonneg_left (by linarith [b]) (sq_nonneg _))

#print axioms smooth_epigraph_rellich_caccioppoli
#print axioms rellichGraphOutward_inner_sq_le
end
end WassersteinHarmonicMapUniqueness
