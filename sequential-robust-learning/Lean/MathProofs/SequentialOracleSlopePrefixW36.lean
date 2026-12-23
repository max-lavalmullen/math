import MathProofs.SequentialPositiveOracleIntegralW36

open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2400000

def oracleH (s : ℝ) := ∫ z in Ioi (0:ℝ), oracleSechDensity s z
def oracleSlopePrefix (a : ℝ) := ∫ t in (0:ℝ)..a, 2*t^3*oracleH t

theorem oracleH_nonneg (s : ℝ) : 0 ≤ oracleH s := by
  unfold oracleH
  exact integral_nonneg (fun z ↦ (oracleSechDensity_bounds s z).1)

theorem continuous_oracleH : Continuous oracleH := by
  have hC : Continuous (fun p : ℝ × ℝ ↦ oracleSechDensity p.1 p.2) := by
    unfold oracleSechDensity oracleE phi
    fun_prop (disch := exact fun p ↦ pow_ne_zero _ (Real.cosh_pos (p.1*p.2)).ne')
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_integral_filter_of_dominated_convergence (bound := phi)
  · exact Eventually.of_forall (fun s ↦ (hC.comp
      (by fun_prop : Continuous (fun z : ℝ ↦ (s,z)))).aestronglyMeasurable)
  · exact Eventually.of_forall (fun s ↦ Eventually.of_forall fun z ↦ by
      have h := oracleSechDensity_bounds s z
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  · exact integrable_phi.restrict
  · exact Eventually.of_forall (fun z ↦ (hC.comp
      (by fun_prop : Continuous (fun s : ℝ ↦ (s,z)))).continuousAt)

theorem oracleH_antitone_nonneg : AntitoneOn oracleH (Ici (0:ℝ)) := by
  intro a ha b hb hab
  apply integral_mono
  · exact integrable_phi.restrict.mono'
      (by unfold oracleSechDensity oracleE phi
          have hC : Continuous (fun z : ℝ ↦ Real.exp (-z^2/2) / Real.sqrt (2*Real.pi) *
              Real.exp (-(b^2 / 2)) / Real.cosh (b*z)^3) := by
            fun_prop (disch := exact fun z ↦ pow_ne_zero _ (Real.cosh_pos (b*z)).ne')
          exact hC.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        have h := oracleSechDensity_bounds b z
        simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  · exact integrable_phi.restrict.mono'
      (by
        have hC : Continuous (oracleSechDensity a) := by
          unfold oracleSechDensity oracleE phi
          fun_prop (disch := exact fun z ↦ pow_ne_zero _ (Real.cosh_pos (a*z)).ne')
        exact hC.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        have h := oracleSechDensity_bounds a z
        simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  · intro z
    unfold oracleSechDensity oracleE
    have hs : Real.exp (-(b^2/2)) ≤ Real.exp (-(a^2/2)) :=
      Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ ha hab 2])
    have hz : Real.cosh (a*z) ≤ Real.cosh (b*z) := by
      have he (x : ℝ) (hx : 0 ≤ x) : Real.cosh (x*z) = Real.cosh (x*|z|) := by
        rcases le_total 0 z with hn|hn
        · rw [abs_of_nonneg hn]
        · rw [abs_of_nonpos hn,mul_neg,Real.cosh_neg]
      rw [he a ha,he b hb]
      apply Real.cosh_le_cosh.mpr
      simp only [abs_mul,abs_abs,abs_of_nonneg (show 0 ≤ a from ha),abs_of_nonneg (show 0 ≤ b from hb)]
      exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
    exact div_le_div₀ (mul_nonneg (phi_pos _).le (Real.exp_nonneg _))
      (mul_le_mul_of_nonneg_left hs (phi_pos _).le) (pow_pos (Real.cosh_pos _) _)
      (pow_le_pow_left₀ (Real.cosh_pos _).le hz _)

theorem oracleFirst_prefix (a : ℝ) (ha : a ≠ 0) :
    integratedSaddleJet 1 a 0 (1/2) = oracleSlopePrefix a/a^3 := by
  rw [oracleRiskFirst_integrated]
  have h : (fun u ↦ ∫ z in Ioi (0:ℝ), oracleFirstPositive a u z) =
      (fun u ↦ (1/a^2)*(2*(a*u)^3*oracleH (a*u))) := by
    funext u
    unfold oracleFirstPositive oracleH
    rw [integral_const_mul]
    field_simp [ha]
    ring
  rw [h,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left (f:=fun t ↦ 2*t^3*oracleH t) ha]
  simp only [mul_zero,mul_one,smul_eq_mul,oracleSlopePrefix]
  field_simp [ha] <;> (left; ring)

theorem oracleSlopePrefix_deriv (a : ℝ) :
    HasDerivAt oracleSlopePrefix (2*a^3*oracleH a) a := by
  have hc : Continuous (fun t : ℝ ↦ 2*t^3*oracleH t) := by
    have HH := continuous_oracleH
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 a)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem oracleSecond_prefix (a : ℝ) (ha : a ≠ 0) :
    integratedSaddleJet 2 a 0 (1/2) =
      2*oracleH a - 3*(oracleSlopePrefix a)/a^4 := by
  have h₀ := hasDerivAt_deriv_J_eval a 0 (1/2) (by norm_num)
  have h₁ (t : ℝ) : deriv (fun x ↦ J x 0 (1/2)) t = integratedSaddleJet 1 t 0 (1/2) :=
    (hasDerivAt_J_eval t 0 (1/2) (by norm_num)).deriv
  have hq := (oracleSlopePrefix_deriv a).div ((hasDerivAt_id a).pow 3) (pow_ne_zero _ ha)
  have he : (fun t ↦ oracleSlopePrefix t/t^3) =ᶠ[nhds a] deriv (fun t ↦ J t 0 (1/2)) := by
    filter_upwards [isOpen_ne.mem_nhds ha] with t ht
    exact (h₁ t).symm ▸ (oracleFirst_prefix t ht).symm
  have hd := hq.congr_of_eventuallyEq he.symm
  rw [h₀.unique hd]
  simp only [id_eq]
  norm_num
  field_simp [ha] <;> ring

#print axioms oracleH_antitone_nonneg
#print axioms oracleFirst_prefix
#print axioms oracleSecond_prefix
end
end MathProofs.SequentialRobustLearning
