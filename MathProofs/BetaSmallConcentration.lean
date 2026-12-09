import MathProofs.BetaTails

/-! First-order small-concentration asymptotics by subtracting the exact endpoint singularity. -/
namespace BetaTails
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

def betaSmallRemainder (a b k y : ℝ) := y^(k*a-1)*((1-y)^(k*b-1)-1)

def betaIntervalMass (a b x k : ℝ) := ∫ y in (0:ℝ)..x, betaKernel (k*a) (k*b) y

theorem beta_remainder_bound {a b x k y : ℝ} (ha : 0 < a)
    (hx : x < 1) (hk : 0 < k) (hkb₀ : 0 ≤ k*b) (hkb₁ : k*b ≤ 1)
    (hy : y ∈ Ioo 0 x) : ‖betaSmallRemainder a b k y‖ ≤ (1-x)⁻¹ := by
  have hY : y < 1 := hy.2.trans hx
  have hY₀ : 0 < 1-y := sub_pos.mpr hY
  have hB : 1 ≤ (1-y)^(k*b-1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hY₀
    (by linarith [hy.1]) (by linarith)
  have hC : (1-y)^(k*b-1) ≤ (1-y)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hY₀ (by linarith [hy.1]) (by linarith)
  have hA : y^(k*a-1) ≤ y⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hy.1 hY.le (by linarith [mul_pos hk ha])
  have hnon := sub_nonneg.mpr hB
  unfold betaSmallRemainder
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.1.le _) hnon)]
  calc
    _ ≤ y⁻¹*((1-y)⁻¹-1) := mul_le_mul hA (sub_le_sub_right hC 1) hnon (inv_nonneg.mpr hy.1.le)
    _ = (1-y)⁻¹ := by field_simp [hy.1.ne',hY₀.ne']
    _ ≤ (1-x)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hx) (sub_le_sub_left hy.2.le 1)

theorem beta_remainder_at_zero {a b y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    betaSmallRemainder a b 0 y = (1-y)⁻¹ := by
  unfold betaSmallRemainder
  simp only [zero_mul,zero_sub,Real.rpow_neg_one]
  field_simp [hy.1.ne',(sub_pos.mpr hy.2).ne']
  <;> ring

theorem beta_remainder_integral_tendsto {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun k => ∫ y in Ioo (0:ℝ) x, betaSmallRemainder a b k y)
      (𝓝[>] 0) (𝓝 (-Real.log (1-x))) := by
  have H : Tendsto (fun k => ∫ y in Ioo (0:ℝ) x, betaSmallRemainder a b k y)
      (𝓝[>] 0) (𝓝 (∫ y in Ioo (0:ℝ) x, (1-y)⁻¹)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1-x)⁻¹)
    · exact Eventually.of_forall (fun k => (by unfold betaSmallRemainder; fun_prop :
        Measurable (betaSmallRemainder a b k)).aestronglyMeasurable)
    · have hK : ∀ᶠ k in 𝓝[>] (0:ℝ), k < 1/b :=
        (gt_mem_nhds (one_div_pos.mpr hb)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hK] with k hk hkB
      have hk' : 0 < k := hk
      have hkb : k*b < 1 := by
        have H := (lt_div_iff₀ hb).1 hkB
        simpa using H
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact beta_remainder_bound ha hx₁ hk' (mul_pos hk' hb).le hkb.le hy
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hy₁ : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans hx₁⟩
      have hc : ContinuousAt (fun k : ℝ => betaSmallRemainder a b k y) 0 := by
        unfold betaSmallRemainder
        exact ((continuousAt_const.rpow (by fun_prop)
          (Or.inl hy.1.ne')).mul
          ((continuousAt_const.rpow (by fun_prop) (Or.inl (sub_pos.mpr hy₁.2).ne')).sub
            continuousAt_const))
      rw [← beta_remainder_at_zero (a := a) (b := b) hy₁]
      exact hc.continuousWithinAt
  have he : (∫ y in Ioo (0:ℝ) x, (1-y)⁻¹) = -Real.log (1-x) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx.le]
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y⁻¹) 1,sub_zero,
      integral_inv_of_pos (sub_pos.mpr hx₁) zero_lt_one,Real.log_div one_ne_zero
        (sub_pos.mpr hx₁).ne', Real.log_one,zero_sub]
  rwa [he] at H

theorem beta_interval_mass_split {a b x k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx₁ : x < 1) (hk : 0 < k) :
    betaIntervalMass a b x k =
      x^(k*a)/(k*a) + ∫ y in Ioo (0:ℝ) x, betaSmallRemainder a b k y := by
  let f := fun y : ℝ => y^(k*a-1)
  have hi : IntervalIntegrable f volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [mul_pos hk ha] : -1 < k*a-1)
  have hkI : IntervalIntegrable (betaKernel (k*a) (k*b)) volume 0 x :=
    (betaKernel_integrable (mul_pos hk ha) (mul_pos hk hb)).mono_set (by
      rw [uIcc_of_le hx.le,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hx₁.le)
  have hEq (y : ℝ) : betaSmallRemainder a b k y = betaKernel (k*a) (k*b) y - f y := by
    unfold betaSmallRemainder betaKernel f
    ring
  have hv : (∫ y in (0:ℝ)..x, f y) = x^(k*a)/(k*a) := by
    unfold f
    rw [integral_rpow (Or.inl (by linarith [mul_pos hk ha] : -1 < k*a-1)),
      sub_add_cancel,Real.zero_rpow (mul_pos hk ha).ne',sub_zero]
  unfold betaIntervalMass
  rw [← hv,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx.le]
  simp only [hEq]
  rw [intervalIntegral.integral_sub hkI hi]
  ring

theorem beta_singular_part_residual {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun k => x^(k*a)/(k*a)-(k*a)⁻¹) (𝓝[>] 0) (𝓝 (Real.log x)) := by
  have hd : HasDerivAt (fun k : ℝ => Real.exp (Real.log x*a*k)) (Real.log x*a) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (Real.log x*a)).exp)
  have H : Tendsto (fun k : ℝ => ((Real.exp (Real.log x*a*k)-1)/k)/a)
      (𝓝[>] 0) (𝓝 ((Real.log x*a)/a)) := by
    have H' := hd.tendsto_slope_zero_right
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using H'.div_const a
  rw [mul_div_cancel_right₀ _ ha.ne'] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : 0 < k := hk
  rw [Real.rpow_def_of_pos hx,show Real.log x*a*k=Real.log x*(k*a) by ring]
  field_simp [ha.ne',hk'.ne']
  <;> ring

theorem beta_interval_mass_residual {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun k => betaIntervalMass a b x k-(k*a)⁻¹)
      (𝓝[>] 0) (𝓝 (Real.log x-Real.log (1-x))) := by
  have H := (beta_singular_part_residual ha hx).add (beta_remainder_integral_tendsto ha hb hx hx₁)
  have he : (fun k => x^(k*a)/(k*a)-(k*a)⁻¹+
      ∫ y in Ioo (0:ℝ) x, betaSmallRemainder a b k y) =ᶠ[𝓝[>] 0]
        (fun k => betaIntervalMass a b x k-(k*a)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [beta_interval_mass_split ha hb hx hx₁ hk]
    ring
  simpa only [sub_eq_add_neg] using H.congr' he


theorem beta_interval_mass_reflected_add {a b x k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx₁ : x < 1) (hk : 0 < k) :
    betaIntervalMass a b x k + betaIntervalMass b a (1-x) k = betaIntervalMass a b 1 k := by
  have hI := betaKernel_integrable (mul_pos hk ha) (mul_pos hk hb)
  have hF : IntervalIntegrable (betaKernel (k*a) (k*b)) volume 0 x := by
    apply hI.mono_set
    rw [uIcc_of_le hx.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx₁.le
  have hR : IntervalIntegrable (betaKernel (k*a) (k*b)) volume x 1 := by
    apply hI.mono_set
    rw [uIcc_of_le hx₁.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left hx.le
  have hEq := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1-x)
    (betaKernel (k*a) (k*b)) (1:ℝ)
  simp only [betaKernel_reflect,sub_zero,sub_sub_cancel] at hEq
  unfold betaIntervalMass
  rw [hEq]
  exact intervalIntegral.integral_add_adjacent_intervals hF hR

theorem beta_slope_small_concentration {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun k => (fixedMeanCDF a b x k-(1-mean a b))/k) (𝓝[>] 0)
      (𝓝 ((Real.log x-Real.log (1-x))/(1/a+1/b))) := by
  let l := 1-mean a b
  let g := Real.log x-Real.log (1-x)
  let N := fun k => betaIntervalMass a b x k-(k*a)⁻¹
  let R := fun k => betaIntervalMass b a (1-x) k-(k*b)⁻¹
  have hN : Tendsto N (𝓝[>] 0) (𝓝 g) := beta_interval_mass_residual ha hb hx hx₁
  have hR : Tendsto R (𝓝[>] 0) (𝓝 (-g)) := by
    have H := beta_interval_mass_residual hb ha (sub_pos.mpr hx₁) (by linarith : 1-x<1)
    rw [sub_sub_cancel] at H
    simpa only [g,neg_sub] using H
  have hk : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hD : Tendsto (fun k => 1/a+1/b+k*(N k+R k)) (𝓝[>] 0) (𝓝 (1/a+1/b)) := by
    have H := (tendsto_const_nhds (x := 1/a+1/b)).add (hk.mul (hN.add hR))
    simpa only [zero_mul,add_zero] using H
  have htop : Tendsto (fun k => (1-l)*N k-l*R k) (𝓝[>] 0) (𝓝 g) := by
    have H := (hN.const_mul (1-l)).sub (hR.const_mul l)
    have he : (1-l)*g-l*(-g)=g := by ring
    rwa [he] at H
  have H := htop.div hD (add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb)).ne'
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk'
  have hk₀ : 0 < k := hk'
  have hSum := beta_interval_mass_reflected_add ha hb hx hx₁ hk₀
  have hTotal : 0 < betaIntervalMass a b 1 k := betaNormalizer_pos (mul_pos hk₀ ha) (mul_pos hk₀ hb)
  have hDen : 1/a+1/b+k*(N k+R k) = k*betaIntervalMass a b 1 k := by
    unfold N R
    rw [← hSum]
    field_simp [ha.ne',hb.ne',hk₀.ne']
    <;> ring
  simp only [Pi.div_apply]
  rw [hDen]
  change ((1-l)*N k-l*R k)/(k*betaIntervalMass a b 1 k) =
    (betaIntervalMass a b x k/betaIntervalMass a b 1 k-l)/k
  rw [div_sub' hTotal.ne',div_div, mul_comm (betaIntervalMass a b 1 k) k]
  congr 1
  unfold l mean N R
  rw [← hSum]
  field_simp [ha.ne',hb.ne',hk₀.ne',(add_pos ha hb).ne']
  <;> ring

theorem beta_tendsto_at_zero {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx₁ : x < 1) :
    Tendsto (fixedMeanCDF a b x) (𝓝[>] 0) (𝓝 (1-mean a b)) := by
  let l := 1-mean a b
  have hk : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have H := (hk.mul (beta_slope_small_concentration ha hb hx hx₁)).add_const l
  simp only [zero_mul,zero_add] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk'
  rw [mul_comm k,div_mul_cancel₀ _ (show 0 < k from hk').ne',sub_add_cancel]

theorem beta_above_zero_limit_eventually {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 1/2 < x) (hx₁ : x < 1) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), 1-mean a b < fixedMeanCDF a b x k := by
  have hx0 : 0 < x := (by norm_num : (0:ℝ) < 1/2).trans hx
  have hp : 0 < (Real.log x-Real.log (1-x))/(1/a+1/b) :=
    div_pos (sub_pos.mpr (Real.log_lt_log (sub_pos.mpr hx₁) (by linarith)))
      (add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb))
  filter_upwards [self_mem_nhdsWithin,
    (beta_slope_small_concentration ha hb hx0 hx₁).eventually (Ioi_mem_nhds hp)] with k hk hval
  exact sub_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ (show 0 < k from hk)).1 hval)

#print axioms beta_interval_mass_residual
#print axioms beta_slope_small_concentration
#print axioms beta_tendsto_at_zero
#print axioms beta_above_zero_limit_eventually
end
end BetaTails
