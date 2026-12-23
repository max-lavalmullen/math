import MathProofs.SequentialNarrowShiftGeometryW47

open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

private theorem differentiableAt_complexFixedStateWeight_w43 {U Y : ℂ → ℂ} {x b w : ℂ}
    (hU : DifferentiableAt ℂ U x) (hY : DifferentiableAt ℂ Y x)
    (hd : (2:ℂ)*(Complex.cosh (b*U x*Y x)+(1-w)/w*Complex.exp (b^2*(U x)^2/2)) ≠ 0) :
    DifferentiableAt ℂ (fun t ↦ complexFixedStateWeightW39 b w (U t) (Y t)) x := by
  have hF := differentiableAt_complexForecast hU hY hd
  have hM : DifferentiableAt ℂ (fun t ↦ complexMixPositiveW39 b w (U t) (Y t)) x := by
    unfold complexMixPositiveW39
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (right_ne_zero_of_mul hd)
  unfold complexFixedStateWeightW39
  dsimp only
  fun_prop (disch := first | assumption | norm_num)

theorem differentiableAt_complexShiftedFixedFirst_narrow_w47 {U Z : ℂ → ℂ} {x : ℂ} {a b w : ℝ}
    (ha : |a| ≤ 19/10) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (hU : DifferentiableAt ℂ U x) (hZ : DifferentiableAt ℂ Z x) (h : ShiftStateDiskNarrowW47 (U x) (Z x)) :
    DifferentiableAt ℂ (fun t ↦ complexShiftedFixedFirstW39 a b w (U t) (Z t)) x := by
  have hplus := differentiableAt_complexFixedStateWeight_w43 hU
    (by fun_prop : DifferentiableAt ℂ (fun t ↦ Z t+(a:ℂ)*U t) x)
    (shiftedForecast_nonzero_narrow_w47 ha hb hw h)
  have hminus := differentiableAt_complexFixedStateWeight_w43 hU
    (by fun_prop : DifferentiableAt ℂ (fun t ↦ -Z t+(a:ℂ)*U t) x)
    (shiftedForecast_nonzero_narrow_w47 ha hb hw h.flip)
  have hp : DifferentiableAt ℂ (fun t ↦ complexPhi (Z t)) x := by unfold complexPhi; fun_prop
  unfold complexShiftedFixedFirstW39
  fun_prop

private theorem shiftedMix_phase_narrow_w47 {a b : ℝ} {u z : ℂ}
    (ha : |a| ≤ 19/10) (hb : |b| ≤ 9/4) (h : ShiftStateDiskNarrowW47 u z) :
    |((b:ℂ)*u*(z+(a:ℂ)*u)).im| ≤ 4/3 ∧ |(((b:ℂ)^2*u^2/2)).im| ≤ 4/3 := by
  constructor
  · rw [show (b:ℂ)*u*(z+(a:ℂ)*u)=(b:ℂ)*(u*z+(a:ℂ)*u^2) by ring]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.add_im,abs_mul]
    have H : |(u*z).im+a*(u^2).im| ≤ 16/27 := by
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

private theorem complex_cosh_norm_upper_narrow_w47 (z : ℂ) :
    ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,Real.cosh_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]

theorem complexShiftedMixPositive_norm_narrow_w47 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 19/10) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (h : ShiftStateDiskNarrowW47 u z) :
    ‖complexMixPositiveW39 b w u (z+(a:ℂ)*u)‖ ≤ 5 := by
  obtain ⟨h1,h2⟩ := shiftedMix_phase_narrow_w47 ha hb h
  let k := (b:ℂ)*u*(z+(a:ℂ)*u)
  let p := (b:ℂ)^2*u^2/2
  let c := (1-w)/w
  let D := Complex.cosh k+(c:ℂ)*Complex.exp p
  have hC : 0 ≤ c := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
  have hD := (phase_denom_re_wide_w46 h1 h2 hC).trans
    ((le_abs_self D.re).trans (Complex.abs_re_le_norm D))
  have hDpos : 0 < ‖D‖ := (by have := Real.cosh_pos k.re; linarith : 0 < Real.cosh k.re/5).trans_le hD
  unfold complexMixPositiveW39
  rw [show (1-(w:ℂ))/(w:ℂ) = (c:ℂ) by unfold c; push_cast; rfl]
  change ‖Complex.cosh k / D‖ ≤ 5
  rw [norm_div,div_le_iff₀ hDpos]
  exact (complex_cosh_norm_upper_narrow_w47 k).trans (by linarith only [hD])

theorem complexShiftedFixedStateWeight_norm_narrow_w47 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 19/10) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (h : ShiftStateDiskNarrowW47 u z) :
    ‖complexFixedStateWeightW39 b w u (z+(a:ℂ)*u)‖ ≤ 500 := by
  let d := 2*complexForecast (b:ℂ) (w:ℂ) u (z+(a:ℂ)*u)
  let m := complexMixPositiveW39 (b:ℂ) (w:ℂ) u (z+(a:ℂ)*u)
  have hd : ‖d‖ ≤ 5 := by
    unfold d
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith only [shiftedForecast_norm_narrow_w47 ha hb hw h]
  have hm := complexShiftedMixPositive_norm_narrow_w47 ha hb hw h
  have h₁ : ‖1-d‖ ≤ 6 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hd])
  have h₂ : ‖m-d^2‖ ≤ 30 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    exact (add_le_add hm (pow_le_pow_left₀ (norm_nonneg _) hd 2)).trans_eq (by norm_num)
  have hU := pow_le_pow_left₀ (norm_nonneg u) h.uNorm 3
  have hB : ‖(b:ℂ)‖ ≤ 9/4 := by simpa using hb
  change ‖(b:ℂ)*u^3*(1-d)*(m-d^2)‖ ≤ 500
  simp only [norm_mul,norm_pow]
  calc
    _ ≤ (9/4)*((15/14:ℝ)^3)*6*30 :=
      mul_le_mul (mul_le_mul (mul_le_mul hB hU (by positivity) (by positivity)) h₁
        (norm_nonneg _) (by positivity)) h₂ (norm_nonneg _) (by positivity)
    _ ≤ _ := by norm_num

theorem complexPhi_norm_for_curvature_narrow_w47 {z : ℂ} (hz : |z.im| ≤ 16/27) :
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

theorem complexShiftedFixedFirst_norm_narrow_w47 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 19/10) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (h : ShiftStateDiskNarrowW47 u z) (hz : ‖z‖ ≤ 23/5) :
    ‖complexShiftedFixedFirstW39 a b w u z‖ ≤ 5000 := by
  have hP := complexShiftedFixedStateWeight_norm_narrow_w47 ha hb hw h
  have hQ := complexShiftedFixedStateWeight_norm_narrow_w47 ha hb hw h.flip
  have hD := (norm_sub_le _ _).trans ((add_le_add hP hQ).trans_eq (by norm_num : (500:ℝ)+500=1000))
  unfold complexShiftedFixedFirstW39
  simp only [norm_mul]
  calc
    _ ≤ (15/14)*(23/5)*(1:ℝ)*1000 :=
      mul_le_mul (mul_le_mul (mul_le_mul h.uNorm hz (norm_nonneg _) (by positivity))
        (complexPhi_norm_for_curvature_narrow_w47 h.zIm) (norm_nonneg _) (by positivity))
        hD (norm_nonneg _) (by positivity)
    _ ≤ _ := by norm_num


#print axioms complexShiftedFixedFirst_norm_narrow_w47
end
end MathProofs.SequentialRobustLearning
