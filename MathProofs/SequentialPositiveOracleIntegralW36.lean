import MathProofs.SequentialPositiveOracleJetW36

open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 3000000

private theorem phi_shift_factor (s z : ℝ) :
    phi (z-s)=phi z*oracleE s*Real.exp (s*z) := by
  unfold phi oracleE
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←Real.exp_add,←Real.exp_add]
  congr 2
  ring

private theorem phi_odd_shift (a u z : ℝ) :
    phi z*gapLikelihoodOdd a u z = (phi (z-a*u)-phi (z+a*u))/2 := by
  rw [show z+a*u=z-(-(a*u)) by ring,phi_shift_factor,phi_shift_factor]
  unfold gapLikelihoodOdd oracleE
  rw [Real.sinh_eq,neg_sq,show -(a*u)*z=-(a*u*z) by ring,
    show (a*u)^2=a^2*u^2 by ring]
  ring

private theorem phi_to_zero : Tendsto phi atTop (𝓝 0) := by
  have hop : Tendsto (fun x : ℝ ↦ -(x^2)/2) atTop atBot := by
    have h := (tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg
      (show -(1:ℝ)/2 < 0 by norm_num)
    exact h.congr' (Eventually.of_forall (fun _ ↦ by ring))
  unfold phi
  simpa only [zero_div] using (Real.tendsto_exp_atBot.comp hop).div_const (Real.sqrt (2*Real.pi))

theorem oracleE_unit (s : ℝ) : oracleE s ∈ Ioc (0:ℝ) 1 := by
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num))

private theorem sinh_quot_bound (t : ℝ) : |Real.sinh t / Real.cosh t^2| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (a:=Real.cosh t^2) (sq_nonneg _)]
  apply (div_le_one (pow_pos (Real.cosh_pos t) 2)).mpr
  have hs : |Real.sinh t| ≤ Real.cosh t := by
    refine (abs_le.mpr ⟨?_,?_⟩)
    · linarith [Real.exp_pos t, Real.cosh_eq t, Real.sinh_eq t]
    · linarith [Real.exp_pos (-t), Real.cosh_eq t, Real.sinh_eq t]
  exact hs.trans (by nlinarith [Real.one_le_cosh t])

private theorem oracleFlux_limit (a u : ℝ) :
    Tendsto (oracleZeroSlopeFlux a u) atTop (𝓝 0) := by
  have hs (s : ℝ) : Tendsto (fun z ↦ phi (z-s)) atTop (𝓝 0) :=
    phi_to_zero.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id) |>.congr'
      (Eventually.of_forall fun z ↦ by simp [Function.comp_apply,sub_eq_add_neg])
  have hO : Tendsto (fun z ↦ phi z*gapLikelihoodOdd a u z) atTop (𝓝 0) := by
    have h := ((hs (a*u)).sub (hs (-(a*u)))).div_const 2
    simpa only [sub_neg_eq_add,sub_self,zero_div,phi_odd_shift] using h
  have hf (z : ℝ) : |phi z*(oracleE (a*u) * (Real.sinh (a*u*z)/Real.cosh (a*u*z)^2))| ≤ phi z := by
    rw [abs_mul,abs_mul,abs_of_pos (phi_pos _),abs_of_pos (oracleE_unit _).1]
    exact (mul_le_mul_of_nonneg_left (mul_le_one₀ (oracleE_unit _).2 (abs_nonneg _)
      (sinh_quot_bound _)) (phi_pos _).le).trans_eq (mul_one _)
  have hT : Tendsto (fun z ↦ phi z*(oracleE (a*u) * (Real.sinh (a*u*z)/Real.cosh (a*u*z)^2))) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using phi_to_zero.neg) phi_to_zero
      (fun z ↦ (abs_le.mp (hf z)).1) (fun z ↦ (abs_le.mp (hf z)).2)
  convert (hO.add hT).const_mul (u^2) using 1
  · funext z
    unfold oracleZeroSlopeFlux
    ring
  · simp

private theorem oracleSechDensity_continuous (s : ℝ) :
    Continuous (oracleSechDensity s) := by
  unfold oracleSechDensity phi
  fun_prop (disch := exact fun z ↦ pow_ne_zero _ (Real.cosh_pos (s*z)).ne' )

theorem oracleSechDensity_bounds (s z : ℝ) :
    oracleSechDensity s z ∈ Icc 0 (phi z) := by
  unfold oracleSechDensity
  have h : 1 ≤ Real.cosh (s*z)^3 := by
    convert pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) (Real.one_le_cosh (s*z)) 3 using 1
    norm_num
  refine ⟨div_nonneg (mul_nonneg (phi_pos z).le (oracleE_unit s).1.le)
    (pow_nonneg (Real.cosh_pos (s*z)).le _),?_⟩
  apply (div_le_iff₀ (pow_pos (Real.cosh_pos (s*z)) 3)).mpr
  exact mul_le_mul_of_nonneg_left ((oracleE_unit s).2.trans h) (phi_pos z).le

private theorem oracleFirstPositive_integrable (a u : ℝ) :
    Integrable (oracleFirstPositive a u) := by
  apply Integrable.const_mul _ (2*a*u^3)
  apply integrable_phi.mono' (oracleSechDensity_continuous (a*u)).aestronglyMeasurable
  exact Eventually.of_forall fun z ↦ by
    have h := oracleSechDensity_bounds (a*u) z
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

theorem oracleRiskFirst_half (a u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ z in Ioi (0:ℝ), realAppendixKernel 1 a 0 (1/2) u z) =
      ∫ z in Ioi (0:ℝ), oracleFirstPositive a u z := by
  have hw : (1:ℝ)/2 ∈ Ioo 0 1 := by norm_num
  have hK : Integrable (realAppendixKernel 1 a 0 (1/2) u) := by
    apply ((gaussianJetEnvelope_integrable (abs_nonneg a)).const_mul 4).mono'
    · exact ((continuous_realAppendixKernel 1 a 0 _ hw).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro z
      have H : realAppendixKernel 1 a 0 (1/2) u z =
          (4*u)*saddleLossKernel 1 a 0 (1/2) (u^2,z) := by
        simp only [realAppendixKernel,positiveLossJet,saddleLossKernel,Real.sqrt_sq hu.1]
        norm_num
        ring
      rw [H,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by exact mul_nonneg (by norm_num) hu.1 : 0 ≤ 4*u)]
      have hU : u^2 ∈ Icc (0:ℝ) 1 :=
        ⟨sq_nonneg _,by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]⟩
      have h := saddleLossKernel_norm_le (1:Fin 3) (b:=0) (z:=z) hw hU (le_refl |a|)
      exact (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) hu.1)).trans (mul_le_mul_of_nonneg_right
        (by linarith [hu.2]) ((norm_nonneg _).trans h))
  have hP := (oracleFirstPositive_integrable a u).integrableOn (s:=Ioi (0:ℝ))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun z _ ↦ oracleZeroSlopeFlux_deriv a u z hu.1) (hP.sub hK.integrableOn) (oracleFlux_limit a u)
  rw [integral_sub hP hK.integrableOn] at h
  have h0 : oracleZeroSlopeFlux a u 0 = 0 := by simp [oracleZeroSlopeFlux,gapLikelihoodOdd]
  rw [h0,sub_zero] at h
  linarith only [h]

theorem oracleRiskFirst_integrated (a : ℝ) :
    integratedSaddleJet 1 a 0 (1/2) =
      ∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), oracleFirstPositive a u z := by
  rw [integratedSaddleJet_appendix (1:Fin 3) a 0 (1/2) (by norm_num)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  exact oracleRiskFirst_half a u hu

#print axioms oracleRiskFirst_integrated
end
end MathProofs.SequentialRobustLearning
