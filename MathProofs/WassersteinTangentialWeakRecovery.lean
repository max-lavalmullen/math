import MathProofs.WassersteinUniformTangentialEnergy
import MathProofs.WassersteinLocalDirectionalDQRecovery

/-! A uniform localized gradient difference-quotient estimate gives a
genuine weak derivative of each gradient component. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1550000 in
theorem tangential_gradient_component_weak_of_energy {G U : Set E} (u : zeroDirichletGraph G)
    (hU : MeasurableSet U) (z e : E) {η : E → ℝ} (ηm : AEStronglyMeasurable η ℒ)
    (ηU : ∀ x ∈ U, η x = 1) {B : ℝ} (B0 : 0 ≤ B) (Bη : ∀ x, ‖η x‖ ≤ B)
    {C : ℝ} (C0 : 0 ≤ C)
    (H : ∀ᶠ t : ℝ in 𝓝[>] 0, (∫ x, (η x)^2*‖graphDQGrad u (t•z) t⁻¹ x‖^2 ∂ℒ) ≤ C) :
    ∃ g : Lp ℝ 2 ℒ, ‖g‖ ≤ ‖e‖*Real.sqrt C ∧
      weakDirectionalDerivative ℒ U z (fun x => inner ℝ (u.val.2 x) e) (⇑g) := by
  let f (x : E) := inner ℝ (u.val.2 x) e
  have mf : MemLp f 2 ℒ := (Lp.memLp u.val.2).inner_const (𝕜 := ℝ) e
  apply weak_direction_of_uniform_local_scalarDQ hU mf z (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  filter_upwards [H] with t h
  let P := scalarLpCut U hU (scalarDQLp t z (mf.toLp f))
  have eq : ‖P‖^2 = ∫ x, (P x)^2 ∂ℒ := by
    simpa only [Lp.toLp_coeFn,Real.norm_eq_abs,sq_abs] using
      vector_norm_sq_eq_integral (Lp.memLp P)
  have aI := (weighted_sq_integrable_bound (graphDQGrad_memLp u (t•z) t⁻¹)
    ηm B0 (Eventually.of_forall Bη)).1
  have pI := ((Lp.memLp P).integrable_sq)
  have pe := scalarLpCut_coe hU (scalarDQLp t z (mf.toLp f))
  have se := scalarDQLp_eq t z mf
  have bound : ∀ᵐ x ∂ℒ, (P x)^2 ≤ ‖e‖^2*((η x)^2*‖graphDQGrad u (t•z) t⁻¹ x‖^2) := by
    filter_upwards [pe,se] with x hp hs
    change P x = U.indicator (⇑(scalarDQLp t z (mf.toLp f))) x at hp
    rw [hp]
    by_cases m : x ∈ U
    · rw [indicator_of_mem m,hs,ηU x m,one_pow,one_mul]
      have eq' : scalarDQ f t x z = inner ℝ (graphDQGrad u (t•z) t⁻¹ x) e := by
        unfold scalarDQ f graphDQGrad
        rw [inner_smul_left,inner_sub_left]
        simp [div_eq_mul_inv,mul_comm]
      rw [eq']
      have Hn := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (graphDQGrad u (t•z) t⁻¹ x) e) 2
      rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_comm] at Hn
      exact Hn
    · rw [indicator_of_notMem m,zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity
  have q := (integral_mono_ae pI (aI.const_mul (‖e‖^2)) bound)
  rw [integral_const_mul,← eq] at q
  have q' := q.trans (mul_le_mul_of_nonneg_left h (sq_nonneg ‖e‖))
  rw [← Real.sq_sqrt C0,← mul_pow] at q'
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp q'

#print axioms tangential_gradient_component_weak_of_energy
end
end WassersteinHarmonicMapUniqueness
