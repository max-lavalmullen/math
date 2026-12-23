import MathProofs.SequentialGapEntropyFluxW33

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1700000

private theorem gapLike_bounds {b u z : ℝ} (hb : b ∈ Icc 0 (9/4)) (hu : u ∈ Icc 0 1)
    (hz : 0 ≤ z) :
    Real.exp (-3) ≤ gapLikelihood b u z ∧ gapLikelihood b u z ≤ Real.exp ((9/4)*z) ∧
      0 ≤ gapLikelihoodOdd b u z ∧ gapLikelihoodOdd b u z ≤ gapLikelihood b u z := by
  have hbU : b*u ≤ 9/4 := mul_le_mul hb.2 hu.2 hu.1 (by norm_num) |>.trans_eq (by ring)
  have hb₀ : 0 ≤ b*u := mul_nonneg hb.1 hu.1
  have haz : 0 ≤ b*u*z := mul_nonneg hb₀ hz
  have heL : Real.exp (-3) ≤ Real.exp (-(b^2*u^2/2)) := by
    apply Real.exp_le_exp.mpr
    have hs := mul_self_le_mul_self hb₀ hbU
    nlinarith only [hs,show b^2*u^2 = (b*u)*(b*u) by ring]
  have heU : Real.exp (-(b^2*u^2/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hc : Real.cosh (b*u*z) ≤ Real.exp (b*u*z) := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (show -(b*u*z) ≤ b*u*z by linarith only [haz])
    linarith only [h]
  have hs : Real.sinh (b*u*z) ≤ Real.cosh (b*u*z) := by
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith only [(Real.exp_pos (-(b*u*z))).le]
  have hl := mul_le_mul heL (Real.one_le_cosh (b*u*z)) (by norm_num) (Real.exp_pos _).le
  have hn := mul_nonneg (Real.exp_pos (-(b^2*u^2/2))).le (Real.sinh_nonneg_iff.mpr haz)
  have hU := (mul_le_mul heU hc (Real.cosh_pos _).le (by norm_num)).trans
    (by simpa only [one_mul] using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hbU hz))
  exact ⟨by simpa [gapLikelihood] using hl, hU, hn,
    mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le⟩

private theorem gapEntropyD_bound {w z x : ℝ} (hw : w ∈ Ioo 0 1) (hw₁ : w ≤ 1/2)
    (hz : 0 ≤ z) (hxL : Real.exp (-3) ≤ x) (hxH : x ≤ Real.exp ((9/4)*z)) :
    |gapEntropyD w x| ≤ 8+(9/2)*z := by
  have hx : 0 < x := (Real.exp_pos _).trans_le hxL
  have hM := gapMix_pos hw hx
  have hl := mul_le_mul_of_nonneg_left hxL hw.1.le
  have hh := mul_le_mul_of_nonneg_left hxH hw.1.le
  have hE₁ := Real.exp_le_one_iff.mpr (by norm_num : (-3:ℝ) ≤ 0)
  have hE₂ := Real.one_le_exp (x := (9/4)*z) (by positivity)
  have hM₁ : Real.exp (-3) ≤ gapMix w x := by
    unfold gapMix
    have hc := mul_le_mul_of_nonneg_left hE₁ (sub_nonneg.mpr hw.2.le)
    nlinarith only [hl,hc]
  have hM₂ : gapMix w x ≤ Real.exp ((9/4)*z) := by
    unfold gapMix
    have hc := mul_le_mul_of_nonneg_left hE₂ (sub_nonneg.mpr hw.2.le)
    nlinarith only [hh,hc]
  have hlogL := (Real.le_log_iff_exp_le hx).mpr hxL
  have hlogH := (Real.log_le_iff_le_exp hx).mpr hxH
  have hMlogL := (Real.le_log_iff_exp_le hM).mpr hM₁
  have hMlogH := (Real.log_le_iff_le_exp hM).mpr hM₂
  have hterm : |(1-x)*w/gapMix w x| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_pos hw.1,abs_of_pos hM,div_le_one hM]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [abs_of_nonneg (sub_nonneg.mpr hx1)]
      unfold gapMix
      nlinarith only [hw₁,mul_nonneg hw.1.le hx.le]
    · rw [abs_of_neg (sub_neg.mpr hx1)]
      unfold gapMix
      nlinarith only [hw.2]
  rw [abs_le] at hterm ⊢
  unfold gapEntropyD
  constructor <;> linarith only [hlogL,hlogH,hMlogL,hMlogH,hterm.1,hterm.2,hz]

theorem exp_neg_le_three_eighths_pow (n : ℕ) :
    Real.exp (-(n:ℝ)) ≤ (3/8:ℝ)^n := by
  have hl : (8:ℝ)/3 ≤ Real.exp 1 := (by norm_num : (8:ℝ)/3 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 8/3)).mpr hl
  rw [Real.exp_neg]
  have hc : Real.exp (n:ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul,mul_one]
  rw [hc,← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg 1)) (by simpa using h) n

theorem gapEntropyFlux_at_ten {b w u : ℝ}
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1) (hw₁ : w ≤ 1/2) (hu : u ∈ Icc 0 1) :
    |gapEntropyFlux b w u 10| ≤ (1:ℝ)/10^9 := by
  obtain ⟨hL,hH,hS,hSH⟩ := gapLike_bounds hb hu (by norm_num : (0:ℝ) ≤ 10)
  have hD := gapEntropyD_bound hw hw₁ (by norm_num : (0:ℝ) ≤ 10) hL hH
  have hphi : phi 10 ≤ Real.exp (-50) := by
    have hr : 1 ≤ Real.sqrt (2*Real.pi) := by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
    unfold phi
    convert div_le_self (Real.exp_nonneg (-50)) hr using 2 <;> norm_num
  unfold gapEntropyFlux
  rw [abs_mul,abs_mul,abs_of_pos (phi_pos _),abs_of_nonneg hS]
  calc
    _ ≤ (Real.exp (-50)*(8+(9/2)*10))*Real.exp ((9/4)*10) :=
      mul_le_mul (mul_le_mul hphi hD (abs_nonneg _) (Real.exp_pos _).le)
        (hSH.trans hH) hS (by positivity)
    _ = 53*Real.exp (-55/2) := by
      rw [mul_comm (Real.exp (-50)),mul_assoc,←Real.exp_add]
      norm_num
    _ ≤ 53*Real.exp (-27) := by gcongr; norm_num
    _ ≤ 53*(3/8:ℝ)^27 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa using exp_neg_le_three_eighths_pow 27
    _ ≤ _ := by norm_num

#print axioms gapEntropyFlux_at_ten
end
end MathProofs.SequentialRobustLearning
