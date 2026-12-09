import MathProofs.BetaSmallConcentration
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Quantitative estimates for the proof-method comparison at small concentration. -/

namespace BetaTails
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

private theorem abs_log_one_sub_le {y : ℝ} (hy : 0 < y) (hy₁ : y < 1) :
    |Real.log (1-y)| ≤ y/(1-y) := by
  have h : 0 < 1-y := sub_pos.mpr hy₁
  rw [abs_of_nonpos (Real.log_nonpos h.le (by linarith)), ← Real.log_inv]
  calc
    _ ≤ (1-y)⁻¹-1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    _ = _ := by field_simp [h.ne']

private def betaRemainderDeriv (a b k y : ℝ) : ℝ :=
  (a*Real.log y)*betaSmallRemainder a b k y +
    (b*Real.log (1-y))*(y^(k*a-1)*(1-y)^(k*b-1))

private theorem betaRemainder_hasDerivAt {a b k y : ℝ} (hy : 0 < y) (hy₁ : y < 1) :
    HasDerivAt (fun k => betaSmallRemainder a b k y) (betaRemainderDeriv a b k y) k := by
  have hA := (Real.hasStrictDerivAt_const_rpow hy (k*a-1)).hasDerivAt.comp k (((hasDerivAt_id k).mul_const a).sub_const 1)
  have hB := (Real.hasStrictDerivAt_const_rpow (sub_pos.mpr hy₁) (k*b-1)).hasDerivAt.comp k (((hasDerivAt_id k).mul_const b).sub_const 1)
  convert hA.mul (hB.sub_const 1) using 1
  simp only [one_mul, id_eq, Function.comp_apply, betaRemainderDeriv, betaSmallRemainder]
  ring

theorem beta_remainder_difference_bound {a b x k y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₁ : x < 1) (hk : 0 < k) (hkb : k*b ≤ 1) (hy : y ∈ Ioo 0 x) :
    ‖betaSmallRemainder a b k y - (1-y)⁻¹‖ ≤
      (a * |Real.log y| *(1-x)⁻¹ + b*((1-x)⁻¹)^2)*k := by
  have hy₁ : y < 1 := hy.2.trans hx₁
  have hy' : 0 < 1-y := sub_pos.mpr hy₁
  have hx' : 0 < 1-x := sub_pos.mpr hx₁
  have hxyInv : (1-y)⁻¹ ≤ (1-x)⁻¹ := inv_anti₀ hx' (by linarith [hy.2])
  rw [← beta_remainder_at_zero (a := a) (b := b) ⟨hy.1,hy₁⟩]
  simpa only [sub_zero] using
    (norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s => betaSmallRemainder a b s y)
      (f' := fun s => betaRemainderDeriv a b s y)
      (C := a * |Real.log y| *(1-x)⁻¹+b*((1-x)⁻¹)^2)
      (fun _ _ => (betaRemainder_hasDerivAt hy.1 hy₁).hasDerivWithinAt)
      (by
        intro s hs
        have hs₀ : 0 ≤ s := hs.1
        have hsB : s*b ≤ 1 := (mul_le_mul_of_nonneg_right hs.2.le hb.le).trans hkb
        have hrem : ‖betaSmallRemainder a b s y‖ ≤ (1-x)⁻¹ := by
          rcases hs₀.eq_or_lt with he|hpos
          · rw [← he,beta_remainder_at_zero ⟨hy.1,hy₁⟩,Real.norm_of_nonneg (inv_nonneg.mpr hy'.le)]
            exact hxyInv
          · exact beta_remainder_bound ha hx₁ hpos (mul_nonneg hs₀ hb.le) hsB hy
        have hYA : y ^ (s*a-1) ≤ y⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy₁.le (by linarith [mul_nonneg hs₀ ha.le])
        have hYB : (1-y) ^ (s*b-1) ≤ (1-y)⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_ge hy' (by linarith [hy.1])
            (by linarith [mul_nonneg hs₀ hb.le])
        unfold betaRemainderDeriv
        apply (norm_add_le _ _).trans
        simp only [norm_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg ha.le, abs_of_nonneg hb.le,
          abs_of_nonneg (Real.rpow_nonneg hy.1.le _), abs_of_nonneg (Real.rpow_nonneg hy'.le _)]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hrem (by positivity)
        · calc
            _ ≤ (b*(y/(1-y)))*(y⁻¹*(1-y)⁻¹) := by
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (abs_log_one_sub_le hy.1 hy₁) hb.le)
                (mul_le_mul hYA hYB (Real.rpow_nonneg hy'.le _) (inv_nonneg.mpr hy.1.le))
                (mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg hy'.le _))
                (mul_nonneg hb.le (div_nonneg hy.1.le hy'.le))
            _ = b*((1-y)⁻¹)^2 := by field_simp [hy.1.ne',hy'.ne']; ring
            _ ≤ b*((1-x)⁻¹)^2 := by gcongr)
      k ⟨hk.le,le_rfl⟩)

private theorem beta_remainder_integral_error {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx₁ : x < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℝ}, 0 < k → k*b ≤ 1 →
      |(∫ y in Ioo (0:ℝ) x, betaSmallRemainder a b k y) + Real.log (1-x)| ≤ C*k := by
  let m := volume.restrict (Ioo (0:ℝ) x)
  let g := fun y : ℝ => a * |Real.log y| * (1-x)⁻¹ + b*((1-x)⁻¹)^2
  have hLog : Integrable Real.log m := by
    apply Integrable.mono_measure (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le |>.1
      intervalIntegral.intervalIntegrable_log')
    apply Measure.restrict_mono
    · exact Ioo_subset_Ioc_self
    · rfl
  have hg : Integrable g m :=
    ((hLog.abs.const_mul a).mul_const _).add (integrable_const _)
  have hgp (y : ℝ) : 0 ≤ g y := by
    dsimp [g]
    exact add_nonneg (mul_nonneg (mul_nonneg ha.le (abs_nonneg _)) (inv_nonneg.mpr (sub_pos.mpr hx₁).le)) (mul_nonneg hb.le (sq_nonneg _))
  refine ⟨∫ y, g y ∂m, integral_nonneg hgp, ?_⟩
  intro k hk hkB
  have hR : Integrable (betaSmallRemainder a b k) m := by
    refine (integrable_const ((1-x)⁻¹ : ℝ)).mono' (by
      have hh : Measurable (betaSmallRemainder a b k) := by unfold betaSmallRemainder; fun_prop
      exact hh.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact beta_remainder_bound ha hx₁ hk (mul_pos hk hb).le hkB hy
  have hI : Integrable (fun y : ℝ => (1-y)⁻¹) m := by
    refine (integrable_const ((1-x)⁻¹ : ℝ)).mono'
      (by exact ((measurable_const.sub measurable_id).inv).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hY : 0 < 1-y := sub_pos.mpr (hy.2.trans hx₁)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hY.le)]
    exact inv_anti₀ (sub_pos.mpr hx₁) (by linarith [hy.2])
  have he : (∫ y : ℝ, (1-y)⁻¹ ∂m) = -Real.log (1-x) := by
    dsimp [m]
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx.le]
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y⁻¹) 1,sub_zero,
      integral_inv_of_pos (sub_pos.mpr hx₁) zero_lt_one,Real.log_div one_ne_zero
        (sub_pos.mpr hx₁).ne',Real.log_one,zero_sub]
  have H : ‖∫ y, betaSmallRemainder a b k y-(1-y)⁻¹ ∂m‖ ≤ ∫ y, g y * k ∂m := by
    apply norm_integral_le_of_norm_le (hg.mul_const k)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact beta_remainder_difference_bound ha hb hx₁ hk hkB hy
  rw [integral_sub hR hI,he,sub_neg_eq_add,integral_mul_const,Real.norm_eq_abs] at H
  exact H

theorem beta_interval_mass_residual_linear_error {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx₁ : x < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in 𝓝[>] (0:ℝ),
      |betaIntervalMass a b x k-(k*a)⁻¹-(Real.log x-Real.log (1-x))| ≤ C*k := by
  obtain ⟨C,hC,hR⟩ := beta_remainder_integral_error ha hb hx hx₁
  let d := Real.log x*a
  refine ⟨d^2/a+C, by positivity, ?_⟩
  have hcont : ContinuousAt (fun k : ℝ => |d*k|) 0 := by fun_prop
  have hsm : ∀ᶠ k in 𝓝[>] (0:ℝ), |d*k| < 1 := by
    apply (hcont.eventually (Iio_mem_nhds (show |d*(0:ℝ)| < 1 by simp))).filter_mono
    exact nhdsWithin_le_nhds
  have hkb : ∀ᶠ k in 𝓝[>] (0:ℝ), k < 1/b :=
    (gt_mem_nhds (one_div_pos.mpr hb)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsm,hkb] with k hk hsmall hkB
  have hk₀ : 0 < k := hk
  have hB : k*b ≤ 1 := ((lt_div_iff₀ hb).1 hkB).le
  have hd : |x^(k*a)/(k*a)-(k*a)⁻¹-Real.log x| ≤ (d^2/a)*k := by
    have he : x^(k*a)/(k*a)-(k*a)⁻¹-Real.log x =
        (Real.exp (d*k)-1-d*k)/(k*a) := by
      rw [Real.rpow_def_of_pos hx, show Real.log x*(k*a)=d*k by dsimp [d]; ring]
      dsimp [d]
      field_simp [ha.ne',hk₀.ne']
      <;> ring
    rw [he,abs_div,abs_of_pos (mul_pos hk₀ ha)]
    apply (div_le_iff₀ (mul_pos hk₀ ha)).2
    convert Real.abs_exp_sub_one_sub_id_le hsmall.le using 1 <;>
      field_simp [ha.ne'] <;> ring
  rw [beta_interval_mass_split ha hb hx hx₁ hk₀]
  have he : x^(k*a)/(k*a) + (∫ y in Ioo (0:ℝ) x, betaSmallRemainder a b k y) -
      (k*a)⁻¹ - (Real.log x-Real.log (1-x)) =
      (x^(k*a)/(k*a)-(k*a)⁻¹-Real.log x) +
      ((∫ y in Ioo (0:ℝ) x, betaSmallRemainder a b k y)+Real.log (1-x)) := by ring
  rw [he,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hd (hR hk₀ hB))

theorem beta_small_concentration_quadratic_error {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx₁ : x < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in 𝓝[>] (0:ℝ),
      |fixedMeanCDF a b x k-(1-mean a b) -
        k * (a*b/(a+b)) * Real.log (x/(1-x))| ≤ C*k^2 := by
  let l := 1-mean a b
  let g := Real.log x-Real.log (1-x)
  let d := 1/a+1/b
  let N := fun k => betaIntervalMass a b x k-(k*a)⁻¹
  let R := fun k => betaIntervalMass b a (1-x) k-(k*b)⁻¹
  let D := fun k => d+k*(N k+R k)
  have hl : 0 ≤ l := by
    dsimp [l,mean]
    have := (div_lt_one (add_pos ha hb)).2 (show a<a+b by linarith)
    linarith
  have hl₁ : 0 ≤ 1-l := by dsimp [l,mean]; linarith [div_pos ha (add_pos ha hb)]
  have hd : 0 < d := add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb)
  obtain ⟨C,hC,hN⟩ := beta_interval_mass_residual_linear_error ha hb hx hx₁
  obtain ⟨E,hE,hR₀⟩ := beta_interval_mass_residual_linear_error hb ha (sub_pos.mpr hx₁)
    (by linarith : 1-x<1)
  have hR : ∀ᶠ k in 𝓝[>] (0:ℝ), |R k-(-g)| ≤ E*k := by
    simpa only [R,g,sub_sub_cancel,neg_sub] using hR₀
  let B := (1-l)*C+l*E
  let M := B + |g/d| *(C+E)
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hl₁ hC) (mul_nonneg hl hE)
  have hM : 0 ≤ M := add_nonneg hB (mul_nonneg (abs_nonneg _) (add_nonneg hC hE))
  refine ⟨M/(d/2),div_nonneg hM (by positivity),?_⟩
  have hD : Tendsto D (𝓝[>] 0) (𝓝 d) := by
    have hNT : Tendsto N (𝓝[>] 0) (𝓝 g) := beta_interval_mass_residual ha hb hx hx₁
    have hRT : Tendsto R (𝓝[>] 0) (𝓝 (-g)) := by
      simpa only [R,g,sub_sub_cancel,neg_sub] using
        beta_interval_mass_residual hb ha (sub_pos.mpr hx₁) (by linarith : 1-x<1)
    have hkT : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have H := (tendsto_const_nhds (x := d)).add (hkT.mul (hNT.add hRT))
    simpa [D] using H
  have hDlow := hD.eventually_const_lt (show d/2 < d by linarith)
  have hsmall : ∀ᶠ k in 𝓝[>] (0:ℝ), k < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall,hDlow,hN,hR] with k hk hk₁ hDk hNk hRk
  have hk₀ : 0 < k := hk
  have hDk₀ : 0 < D k := lt_trans (by positivity) hDk
  have hNk' : |N k-g| ≤ C*k := hNk
  have hsum : |N k+R k| ≤ (C+E)*k := calc
    _ = |(N k-g)+(R k-(-g))| := by congr 1; ring
    _ ≤ |N k-g|+|R k-(-g)| := abs_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add hNk' hRk
  have hDerr : |d-D k| ≤ (C+E)*k := calc
    _ = k * |N k+R k| := by
      rw [show d-D k = -(k*(N k+R k)) by dsimp [D]; ring, abs_neg, abs_mul, abs_of_pos hk₀]
    _ ≤ 1*((C+E)*k) := mul_le_mul hk₁.le hsum (abs_nonneg _) zero_le_one
    _ = _ := one_mul _
  have hU : |(1-l)*N k-l*R k-g| ≤ B*k := calc
    _ = |(1-l)*(N k-g)+(-l)*(R k-(-g))| := by congr 1; ring
    _ ≤ |(1-l)*(N k-g)|+|(-l)*(R k-(-g))| := abs_add_le _ _
    _ = (1-l) * |N k-g|+l * |R k-(-g)| := by rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hl₁,abs_of_nonneg hl]
    _ ≤ _ := by
      dsimp [B]
      rw [add_mul,mul_assoc,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hNk' hl₁) (mul_le_mul_of_nonneg_left hRk hl)
  have hMass := beta_interval_mass_reflected_add ha hb hx hx₁ hk₀
  have hDen : D k = k*betaIntervalMass a b 1 k := by
    unfold D d N R
    rw [← hMass]
    field_simp [ha.ne',hb.ne',hk₀.ne'] <;> ring
  have hquot : fixedMeanCDF a b x k-l = k*(((1-l)*N k-l*R k)/(D k)) := by
    rw [hDen]
    change betaIntervalMass a b x k/betaIntervalMass a b 1 k-l = _
    have hTotal : 0 < betaIntervalMass a b 1 k := betaNormalizer_pos (mul_pos hk₀ ha) (mul_pos hk₀ hb)
    rw [div_sub' hTotal.ne']
    have he : betaIntervalMass a b x k-l*betaIntervalMass a b 1 k = (1-l)*N k-l*R k := by
      unfold N R l mean
      rw [← hMass]
      field_simp [ha.ne',hb.ne',hk₀.ne',(add_pos ha hb).ne'] <;> ring
    rw [mul_comm (betaIntervalMass a b 1 k) l, he]
    field_simp [hTotal.ne',hk₀.ne'] <;> ring
  have hc : (a*b/(a+b))*Real.log (x/(1-x)) = g/d := by
    rw [Real.log_div hx.ne' (sub_pos.mpr hx₁).ne']
    change (a*b/(a+b))*g = g/d
    unfold d
    field_simp [ha.ne',hb.ne',(add_pos ha hb).ne'] <;> ring
  rw [show 1-mean a b = l from rfl,hquot,mul_assoc,hc,← mul_sub,abs_mul,abs_of_pos hk₀]
  have hfrac : ((1-l)*N k-l*R k)/(D k)-g/d =
      (((1-l)*N k-l*R k-g)+(g/d)*(d-D k))/(D k) := by
    field_simp [hDk₀.ne',hd.ne'] <;> ring
  rw [hfrac,abs_div,abs_of_pos hDk₀]
  have H : |(1-l)*N k-l*R k-g+g/d*(d-D k)| ≤ M*k := calc
    _ ≤ |(1-l)*N k-l*R k-g|+|(g/d)*(d-D k)| := abs_add_le _ _
    _ ≤ B*k+|g/d| *((C+E)*k) := by
      rw [abs_mul]
      exact add_le_add hU (mul_le_mul_of_nonneg_left hDerr (abs_nonneg _))
    _ = _ := by dsimp [M]; ring
  calc
    _ ≤ k*((M*k)/(d/2)) := by
      apply mul_le_mul_of_nonneg_left _ hk₀.le
      exact (div_le_div_of_nonneg_right H hDk₀.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hM hk₀.le) (by positivity) hDk.le)
    _ = _ := by ring

#print axioms beta_small_concentration_quadratic_error
#print axioms beta_interval_mass_residual_linear_error
#print axioms beta_remainder_difference_bound
#print axioms beta_remainder_integral_error
end
end BetaTails
