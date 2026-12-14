import MathProofs.SequentialFixedStateCurvatureDiskW39

open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1800000

private theorem shiftedMix_phase_w39 {a b : ℝ} {u z : ℂ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (h : ShiftStateDiskW38 u z) :
    |((b:ℂ)*u*(z+(a:ℂ)*u)).im| ≤ 1 ∧ |(((b:ℂ)^2*u^2/2)).im| ≤ 1 := by
  constructor
  · rw [show (b:ℂ)*u*(z+(a:ℂ)*u)=(b:ℂ)*(u*z+(a:ℂ)*u^2) by ring]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.add_im,abs_mul]
    have H : |(u*z).im+a*(u^2).im| ≤ 4/9 := by
      calc
        _ ≤ |(u*z).im|+|a*(u^2).im| := abs_add_le _ _
        _ ≤ _ := (add_le_add_left (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)) _).trans h.joint
    exact (mul_le_mul hb H (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 9/4)).trans (by norm_num)
  · rw [show (b:ℂ)^2*u^2/2 = ((b^2/2:ℝ):ℂ)*u^2 by push_cast; ring]
    have H := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at H
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ b^2/2)]
    exact (mul_le_mul (by linarith only [H] : b^2/2 ≤ (81:ℝ)/32)
      h.u2Im (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem complex_cosh_norm_upper_w39 (z : ℂ) :
    ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,Real.cosh_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]

theorem complexShiftedMixPositive_norm_w39 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (h : ShiftStateDiskW38 u z) :
    ‖complexMixPositiveW39 b w u (z+(a:ℂ)*u)‖ ≤ 2 := by
  obtain ⟨h1,h2⟩ := shiftedMix_phase_w39 ha hb h
  let k := (b:ℂ)*u*(z+(a:ℂ)*u)
  let p := (b:ℂ)^2*u^2/2
  let c := (1-w)/w
  let D := Complex.cosh k+(c:ℂ)*Complex.exp p
  have hC : 0 ≤ c := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
  have hD := (forecast_complex_denominator_re h1 h2 hC).trans
    ((le_abs_self D.re).trans (Complex.abs_re_le_norm D))
  have hDpos : 0 < ‖D‖ := (by have := Real.cosh_pos k.re; linarith : 0 < Real.cosh k.re/2).trans_le hD
  unfold complexMixPositiveW39
  rw [show (1-(w:ℂ))/(w:ℂ) = (c:ℂ) by unfold c; push_cast; rfl]
  change ‖Complex.cosh k / D‖ ≤ 2
  rw [norm_div,div_le_iff₀ hDpos]
  exact (complex_cosh_norm_upper_w39 k).trans (by linarith only [hD])

theorem complexShiftedFixedStateWeight_norm_w39 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (h : ShiftStateDiskW38 u z) :
    ‖complexFixedStateWeightW39 b w u (z+(a:ℂ)*u)‖ ≤ 44 := by
  let d := 2*complexForecast (b:ℂ) (w:ℂ) u (z+(a:ℂ)*u)
  let m := complexMixPositiveW39 (b:ℂ) (w:ℂ) u (z+(a:ℂ)*u)
  have hd : ‖d‖ ≤ 2 := by
    unfold d
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith only [shiftedForecast_norm_w38 ha hb hw h]
  have hm := complexShiftedMixPositive_norm_w39 ha hb hw h
  have h₁ : ‖1-d‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hd])
  have h₂ : ‖m-d^2‖ ≤ 6 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    exact (add_le_add hm (pow_le_pow_left₀ (norm_nonneg _) hd 2)).trans_eq (by norm_num)
  have hU := pow_le_pow_left₀ (norm_nonneg u) h.uNorm 3
  have hB : ‖(b:ℂ)‖ ≤ 9/4 := by simpa using hb
  change ‖(b:ℂ)*u^3*(1-d)*(m-d^2)‖ ≤ 44
  simp only [norm_mul,norm_pow]
  calc
    _ ≤ (9/4)*((41/40:ℝ)^3)*3*6 :=
      mul_le_mul (mul_le_mul (mul_le_mul hB hU (by positivity) (by positivity)) h₁
        (norm_nonneg _) (by positivity)) h₂ (norm_nonneg _) (by positivity)
    _ ≤ _ := by norm_num

theorem complexPhi_norm_for_curvature_w39 {z : ℂ} (hz : |z.im| ≤ 2/5) :
    ‖complexPhi z‖ ≤ 1 := by
  unfold complexPhi
  rw [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_one (by positivity : 0 < Real.sqrt (2*Real.pi))).2
  have H := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at H
  rw [Complex.div_ofNat_re,Complex.neg_re,pow_two,Complex.mul_re]
  have hE : -(z.re*z.re-z.im*z.im)/2 ≤ (1:ℝ)/2 := by nlinarith only [H,sq_nonneg z.re]
  have h2 : Real.exp (1/2) ≤ 2 := by
    have X : (Real.exp (1/2))^2 ≤ (2:ℝ)^2 := by
      rw [pow_two,←Real.exp_add,show (1/2:ℝ)+1/2=1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) X
  exact ((Real.exp_le_exp.mpr hE).trans h2).trans
    (by simpa using Real.sqrt_le_sqrt (show (2:ℝ)^2 ≤ 2*Real.pi by linarith [Real.pi_gt_three]))

theorem complexShiftedFixedFirst_norm_w39 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (h : ShiftStateDiskW38 u z) (hz : ‖z‖ ≤ 13/2) :
    ‖complexShiftedFixedFirstW39 a b w u z‖ ≤ 600 := by
  have hP := complexShiftedFixedStateWeight_norm_w39 ha hb hw h
  have hQ := complexShiftedFixedStateWeight_norm_w39 ha hb hw h.flip
  have hD := (norm_sub_le _ _).trans ((add_le_add hP hQ).trans_eq (by norm_num : (44:ℝ)+44=88))
  unfold complexShiftedFixedFirstW39
  simp only [norm_mul]
  calc
    _ ≤ (41/40)*(13/2)*(1:ℝ)*88 :=
      mul_le_mul (mul_le_mul (mul_le_mul h.uNorm hz (norm_nonneg _) (by positivity))
        (complexPhi_norm_for_curvature_w39 h.zIm) (norm_nonneg _) (by positivity))
        hD (norm_nonneg _) (by positivity)
    _ ≤ _ := by norm_num

#print axioms complexShiftedFixedFirst_norm_w39
end
end MathProofs.SequentialRobustLearning
