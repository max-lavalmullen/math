import MathProofs.SequentialEntropyQuadratureW33
import MathProofs.SequentialSlopeEntropyDivergenceW33

open scoped Topology NNReal
open Set MeasureTheory Complex
namespace MathProofs.SequentialRobustLearning.SlopeEntropyQuadratureW33
noncomputable section
set_option maxHeartbeats 1900000

private theorem cosh_norm_le_exp_abs_re (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp |z.re| := by
  rw [Complex.cosh,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  have hp := Real.exp_le_exp.mpr (le_abs_self z.re)
  have hm := Real.exp_le_exp.mpr (neg_le_abs z.re)
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
  linarith only [hp,hm]

private theorem entropyDisk_component_bounds {c : ℝ} {z : ℂ} (hc : c ∈ Icc 0 10)
    (hz : z ∈ Metric.closedBall (c:ℂ) (1/4)) : |z.re| ≤ 41/4 ∧ |z.im| ≤ 1/4 := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have hr := (Complex.abs_re_le_norm (z-(c:ℂ))).trans hz
  have hi := (Complex.abs_im_le_norm (z-(c:ℂ))).trans hz
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hr hi
  have hh := abs_le.mp hr
  exact ⟨abs_le.mpr ⟨by linarith only [hh.1,hc.1],by linarith only [hh.2,hc.2]⟩,hi⟩

private theorem entropyDisk_L_bounds {b c : ℝ} {z : ℂ} (hb : b ∈ Icc 0 (9/4))
    (hc : c ∈ Icc 0 10) (hz : z ∈ Metric.closedBall (c:ℂ) (1/4)) :
    (1:ℝ)/54 ≤ (complexGapLike b z).re ∧ ‖complexGapLike b z‖ ≤ (3:ℝ)^24 := by
  obtain ⟨hr,hi⟩ := entropyDisk_component_bounds hc hz
  have hZIm : |((b:ℂ)*z).im| ≤ 1 := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_nonneg hb.1]
    exact (mul_le_mul hb.2 hi (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hZRe : |((b:ℂ)*z).re| ≤ 24 := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_nonneg hb.1]
    exact (mul_le_mul hb.2 hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hce := mul_le_mul_of_nonneg_right (Real.one_le_cosh (((b:ℂ)*z).re))
    (by norm_num : (0:ℝ) ≤ 1/2)
  have hco := mul_le_mul_of_nonneg_left (real_cos_ge_half hZIm)
    (Real.cosh_pos (((b:ℂ)*z).re)).le
  have hcL : 1/2 ≤ (Complex.cosh ((b:ℂ)*z)).re := by
    rw [complex_cosh_re_product]
    linarith only [hce,hco]
  have hpU : Real.exp (-(b^2/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hExp := Real.exp_one_lt_d9.le.trans (by norm_num : 2.7182818286 ≤ (3:ℝ))
  have hExp3 : Real.exp 3 ≤ (3:ℝ)^3 := by
    have H := pow_le_pow_left₀ (Real.exp_pos 1).le hExp 3
    rwa [← Real.exp_nat_mul,mul_one, Nat.cast_ofNat] at H
  have hpL : (1:ℝ)/27 ≤ Real.exp (-(b^2/2)) := by
    have hh := (inv_le_inv₀ (show (0:ℝ) < 3^3 by norm_num) (Real.exp_pos 3)).mpr hExp3
    rw [← Real.exp_neg] at hh
    have hf : (1:ℝ)/27 ≤ Real.exp (-3) := by norm_num at hh ⊢; exact hh
    refine hf.trans (Real.exp_le_exp.mpr ?_)
    have H := pow_le_pow_left₀ hb.1 hb.2 2
    nlinarith only [H]
  constructor
  · rw [complexGapLike,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (by norm_num : (1:ℝ)/54 = (1/27)*(1/2)) ▸
      mul_le_mul hpL hcL (by norm_num) (Real.exp_pos _).le
  · have h0 := (cosh_norm_le_exp_abs_re ((b:ℂ)*z)).trans (Real.exp_le_exp.mpr hZRe)
    rw [complexGapLike,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul hpU h0 (norm_nonneg _) zero_le_one).trans ?_
    have H := pow_le_pow_left₀ (Real.exp_pos 1).le hExp 24
    rw [← Real.exp_nat_mul,mul_one, Nat.cast_ofNat] at H
    simpa only [one_mul] using H

private theorem entropyDisk_M_bounds {w : ℝ} {L : ℂ}
    (hw : w ∈ Ioo 0 1) (hw₁ : w ≤ 1/2) (hL : 1/54 ≤ L.re)
    (hLn : ‖L‖ ≤ (3:ℝ)^24) :
    1/2 ≤ (complexGapMix w L).re ∧ ‖complexGapMix w L‖ ≤ (3:ℝ)^25 := by
  constructor
  · simp only [complexGapMix,Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith only [hw₁,mul_nonneg hw.1.le (show 0 ≤ L.re by linarith only [hL])]
  · unfold complexGapMix
    refine (norm_add_le ..).trans ?_
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hw.2.le),norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hw.1]
    have h := mul_le_mul hw.2.le hLn (norm_nonneg _) zero_le_one
    norm_num at h ⊢
    linarith only [h,hw.1]

private theorem entropy_log_norm {x : ℂ} (hL : 1/54 ≤ x.re) (hU : ‖x‖ ≤ (3:ℝ)^25) :
    ‖Complex.log x‖ ≤ 55 := by
  have hn : 1/54 ≤ ‖x‖ := hL.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hn₀ : 0 < ‖x‖ := (by norm_num : (0:ℝ) < 1/54).trans_le hn
  have hLo : -6 ≤ Real.log ‖x‖ := by
    apply (Real.le_log_iff_exp_le hn₀).mpr
    have he : (8:ℝ)/3 ≤ Real.exp 1 :=
      (by norm_num : (8:ℝ)/3 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) he 6
    rw [←Real.exp_nat_mul,mul_one,Nat.cast_ofNat] at hh
    have hp : 54 ≤ Real.exp 6 := (by norm_num : (54:ℝ) ≤ (8/3)^6).trans hh
    have hv := (inv_le_inv₀ (Real.exp_pos 6) (by norm_num : (0:ℝ) < 54)).mpr hp
    rw [← Real.exp_neg] at hv
    exact (by simpa only [one_div] using hv : Real.exp (-6) ≤ 1/54).trans hn
  have hHi : Real.log ‖x‖ ≤ 50 := by
    apply (Real.log_le_iff_le_exp hn₀).mpr
    have he : (3:ℝ) ≤ Real.exp 2 := by
      have hOne := Real.exp_one_gt_d9.le
      have hP := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) hOne 2
      rw [← Real.exp_nat_mul,mul_one,Nat.cast_ofNat] at hP
      exact (by norm_num : (3:ℝ) ≤ 2.7182818283^2).trans hP
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) he 25
    rw [← Real.exp_nat_mul] at h
    exact hU.trans (by norm_num at h ⊢; exact h)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.log_re,Complex.log_im]
  have hi := (Complex.abs_arg_le_pi x).trans (by linarith [Real.pi_lt_four] : Real.pi ≤ 4)
  have hr : |Real.log ‖x‖| ≤ 50 := abs_le.mpr ⟨by linarith only [hLo],hHi⟩
  linarith only [hr,hi]

private theorem phi_disk_bound {c : ℝ} {z : ℂ} (hc : c ∈ Icc 0 10)
    (hz : z ∈ Metric.closedBall (c:ℂ) (1/4)) : ‖complexPhi z‖ ≤ 3 := by
  obtain ⟨_,hi⟩ := entropyDisk_component_bounds hc hz
  have hm := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hm
  have hr : 1 ≤ Real.sqrt (2*Real.pi) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  unfold complexPhi
  rw [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.div_ofNat_re,Complex.neg_re,pow_two,Complex.mul_re]
  refine (div_le_self (Real.exp_pos _).le hr).trans ?_
  exact (Real.exp_le_exp.mpr (by nlinarith only [hm,sq_nonneg z.re] : -(z.re*z.re-z.im*z.im)/2 ≤ 1)).trans
    (Real.exp_one_lt_d9.le.trans (by norm_num))

def complexSlopeOdd (b : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (-(b^2/2)):ℝ)*Complex.sinh ((b:ℂ)*z)
def complexSlopeD (b : ℝ) (z : ℂ) : ℂ := z*complexSlopeOdd b z-(b:ℂ)*complexGapLike b z
def complexSlopeH (b w : ℝ) (z : ℂ) : ℂ :=
  Complex.log (complexGapLike b z)-Complex.log (complexGapMix w (complexGapLike b z))
def complexSlopeTerminal (b w : ℝ) (z : ℂ) : ℂ :=
  let L := complexGapLike b z
  let M := complexGapMix w L
  let Q := (b:ℂ)*complexSlopeD b z
  complexPhi z*(Q+(Q-2*L)*complexSlopeH b w z+(2*((1-w)/w):ℝ)*Complex.log M)

private theorem slopeDisk_bound {b w c : ℝ} {z : ℂ}
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1) (hw₀ : 10/21 ≤ w) (hw₁ : w ≤ 1/2)
    (hc : c ∈ Icc 0 10) (hz : z ∈ Metric.closedBall (c:ℂ) (1/4)) :
    ‖complexSlopeTerminal b w z‖ ≤ (10:ℝ)^16 := by
  let L := complexGapLike b z
  let M := complexGapMix w L
  obtain ⟨hL,hLn⟩ := entropyDisk_L_bounds hb hc hz
  obtain ⟨hM,hMn⟩ := entropyDisk_M_bounds hw hw₁ hL hLn
  obtain ⟨hr,hi⟩ := entropyDisk_component_bounds hc hz
  have hZ : ‖z‖ ≤ 21/2 := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [hr,hi])
  have hSR : |((b:ℂ)*z).re| ≤ 24 := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_nonneg hb.1]
    exact (mul_le_mul hb.2 hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hsC : Real.cosh (((b:ℂ)*z).re) ≤ Real.exp 24 := by
    have h := cosh_norm_le_exp_abs_re (((b:ℂ)*z).re : ℂ)
    rw [←Complex.ofReal_cosh,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _),Complex.ofReal_re] at h
    exact h.trans (Real.exp_le_exp.mpr hSR)
  have hS : ‖complexSlopeOdd b z‖ ≤ (3:ℝ)^24 := by
    have he : Real.exp (-(b^2/2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hp := pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num : 2.7182818286 ≤ (3:ℝ))) 24
    rw [←Real.exp_nat_mul,mul_one,Nat.cast_ofNat] at hp
    rw [complexSlopeOdd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hn := (norm_complex_sinh_le_real_cosh ((b:ℂ)*z)).trans (hsC.trans hp)
    exact (mul_le_mul he hn (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hbN : ‖(b:ℂ)‖ ≤ 9/4 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2
  have hD : ‖complexSlopeD b z‖ ≤ 13*(3:ℝ)^24 := by
    unfold complexSlopeD
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,norm_mul]
    have h1 := mul_le_mul hZ hS (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 21/2)
    have h2 := mul_le_mul hbN hLn (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 9/4)
    linarith only [h1,h2]
  have hQ : ‖(b:ℂ)*complexSlopeD b z‖ ≤ (117/4)*(3:ℝ)^24 := by
    rw [norm_mul]
    exact (mul_le_mul hbN hD (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsub : ‖(b:ℂ)*complexSlopeD b z-2*L‖ ≤ (125/4)*(3:ℝ)^24 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul (2:ℂ) L,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith only [hQ,hLn]
  have hLL := entropy_log_norm hL (hLn.trans (by norm_num))
  have hLM := entropy_log_norm (by linarith only [hM]) hMn
  have hlog : ‖complexSlopeH b w z‖ ≤ 110 := by
    unfold complexSlopeH
    exact (norm_sub_le ..).trans (by linarith only [hLL,hLM])
  have hR : ‖((2*((1-w)/w):ℝ):ℂ)‖ ≤ 3 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le))]
    have h := (div_le_iff₀ hw.1).mpr (by linarith only [hw₀] : 1-w ≤ (11/10)*w)
    linarith only [h]
  let Q := (b:ℂ)*complexSlopeD b z
  change ‖complexPhi z*(Q+(Q-2*L)*complexSlopeH b w z+((2*((1-w)/w):ℝ):ℂ)*Complex.log M)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul (phi_disk_bound hc hz) (norm_add_le ..) (norm_nonneg _) (by norm_num)).trans ?_
  have h1 := norm_add_le Q ((Q-2*L)*complexSlopeH b w z)
  have h2 : ‖(Q-2*L)*complexSlopeH b w z‖ ≤ ((125/4)*(3:ℝ)^24)*110 := by
    rw [norm_mul]
    exact mul_le_mul hsub hlog (norm_nonneg _) (by norm_num)
  have h3 : ‖((2*((1-w)/w):ℝ):ℂ)*Complex.log M‖ ≤ 3*55 := by
    rw [norm_mul]
    exact mul_le_mul hR hLM (norm_nonneg _) (by norm_num)
  change ‖Q‖ ≤ _ at hQ
  have hj := h1.trans (add_le_add hQ h2)
  exact (mul_le_mul_of_nonneg_left (add_le_add hj h3) (by norm_num)).trans (by norm_num)


private theorem slopeTerminal_ofReal {b w z : ℝ} (hw : w ∈ Ioo 0 1) :
    complexSlopeTerminal b w z = (slopeEntropyDensity b w 1 z : ℂ) := by
  let L := gapLikelihood b 1 z
  let S := gapLikelihoodOdd b 1 z
  let M := gapMix w L
  have hL : 0 < L := gapLikelihood_pos ..
  have hM : 0 < M := gapMix_pos hw hL
  have eL : complexGapLike b z = (L:ℂ) := by
    simp [complexGapLike,L,gapLikelihood,Complex.ofReal_mul,Complex.ofReal_cosh]
  have eS : complexSlopeOdd b z = (S:ℂ) := by
    simp [complexSlopeOdd,S,gapLikelihoodOdd,Complex.ofReal_mul,Complex.ofReal_sinh]
  have eM : complexGapMix w L = (M:ℂ) := by simp [complexGapMix,M,gapMix]
  have real_eq : slopeEntropyDensity b w 1 z =
      phi z * (b*(z*S-b*L)+(b*(z*S-b*L)-2*L)*(Real.log L-Real.log M)+
        2*((1-w)/w)*Real.log M) := by
    unfold slopeEntropyDensity
    simp only [slopeCorrEntropy,slopeEntropyLog,slopeLikeA,mul_one,one_mul]
    change phi z * (b*(z*S-b*L)*(1+(Real.log L-Real.log M))-2*(L*Real.log L-M*Real.log M/w)) = _
    field_simp [hw.1.ne']
    unfold M gapMix
    ring <;> exact Or.inl trivial
  rw [real_eq]
  simp only [complexSlopeTerminal,complexSlopeD,complexSlopeH,eL,eS,eM,complexPhi_ofReal,
    ←Complex.ofReal_log hL.le,←Complex.ofReal_log hM.le,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_ofNat]

private theorem slopeTerminal_continuous {b w : ℝ} (hw : w ∈ Ioo 0 1) :
    Continuous (slopeEntropyDensity b w 1) := by
  have hL : Continuous (gapLikelihood b 1) := by unfold gapLikelihood; fun_prop
  have hS : Continuous (gapLikelihoodOdd b 1) := by unfold gapLikelihoodOdd; fun_prop
  have hM : Continuous (fun z ↦ gapMix w (gapLikelihood b 1 z)) := by
    unfold gapMix
    exact continuous_const.add (continuous_const.mul hL)
  have hC : ContinuousOn (slopeCorrEntropy w) (Ioi (0:ℝ)) := by
    intro x hx
    exact (slopeCorrEntropy_hasDerivAt hw hx).continuousAt.continuousWithinAt
  have hCorr := hC.comp_continuous hL (fun z ↦ gapLikelihood_pos b 1 z)
  have hLog : Continuous (fun z ↦ slopeEntropyLog w (gapLikelihood b 1 z)) :=
    (hL.log fun z ↦ (gapLikelihood_pos b 1 z).ne').sub
      (hM.log fun z ↦ (gapMix_pos hw (gapLikelihood_pos b 1 z)).ne')
  have hp : Continuous phi := continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_phi z).continuousAt
  unfold slopeEntropyDensity slopeLikeA
  dsimp only
  fun_prop

private theorem slopeDisk_diff {b w c : ℝ} (hb : b ∈ Icc 0 (9/4))
    (hw : w ∈ Ioo 0 1) (hw₁ : w ≤ 1/2) (hc : c ∈ Icc 0 10) :
    DiffContOnCl ℂ (complexSlopeTerminal b w) (Metric.ball (c:ℂ) (1/4)) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hz' := Metric.closure_ball_subset_closedBall hz
  obtain ⟨hL,hLn⟩ := entropyDisk_L_bounds hb hc hz'
  obtain ⟨hM,_⟩ := entropyDisk_M_bounds hw hw₁ hL hLn
  have hLd : Differentiable ℂ (complexGapLike b) := by unfold complexGapLike; fun_prop
  have hMd : Differentiable ℂ (fun x ↦ complexGapMix w (complexGapLike b x)) := by
    unfold complexGapMix
    fun_prop
  have hOd : Differentiable ℂ (complexSlopeOdd b) := by unfold complexSlopeOdd; fun_prop
  have hQ : Differentiable ℂ (fun x ↦ (b:ℂ)*complexSlopeD b x) := by
    unfold complexSlopeD
    fun_prop
  have hPhi : Differentiable ℂ complexPhi := by
    unfold complexPhi
    apply (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-z^2/2))).div_const
  have hLogL := (Complex.differentiableAt_log (mem_slitPlane_iff.mpr
    (Or.inl (lt_of_lt_of_le (by norm_num) hL)))).comp z hLd.differentiableAt
  have hLogM := (Complex.differentiableAt_log (mem_slitPlane_iff.mpr
    (Or.inl (lt_of_lt_of_le (by norm_num) hM)))).comp z hMd.differentiableAt
  have hH := hLogL.sub hLogM
  have hTwoL : DifferentiableAt ℂ (fun x ↦ (2:ℂ)*complexGapLike b x) z :=
    (differentiableAt_const (c := (2:ℂ))).mul hLd.differentiableAt
  have hAll := hPhi.differentiableAt.mul
    ((hQ.differentiableAt.add ((hQ.differentiableAt.sub hTwoL).mul hH)).add
      ((differentiableAt_const (c := (((2*((1-w)/w)):ℝ):ℂ))).mul hLogM))
  exact hAll.differentiableWithinAt

def slopeTerminalRuleW33 (b w : ℝ) : ℝ :=
  compositePanelRule 0 10 entropyPanelsW33 (slopeEntropyDensity b w 1)

theorem slopeTerminalRule_error {b w : ℝ} (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hw₀ : 10/21 ≤ w) (hw₁ : w ≤ 1/2) :
    |(∫ z in (0:ℝ)..10, slopeEntropyDensity b w 1 z)-slopeTerminalRuleW33 b w| ≤ (5:ℝ)/10^8 := by
  have hx (j : ℕ) (hj : j < entropyPanelsW33) :
      HasTightPanelExtension (slopeEntropyDensity b w 1) (panelCenter 0 10 entropyPanelsW33 j)
        (panelStep 0 10 entropyPanelsW33/2) (10^16) := by
    have hc : panelCenter (0:ℝ) 10 entropyPanelsW33 j ∈ Icc 0 10 := by
      simpa using (panelNode_mem (by norm_num : (0:ℝ) ≤ 10) (by decide) hj (x:=0) (by norm_num))
    refine ⟨1/4,complexSlopeTerminal b w,by norm_num,by norm_num [panelStep,entropyPanelsW33],
      slopeDisk_diff hb hw hw₁ hc, ?_,?_⟩
    · intro z hz
      exact slopeDisk_bound hb hw hw₀ hw₁ hc (Metric.sphere_subset_closedBall hz)
    · intro z _
      simpa using (congrArg Complex.re (slopeTerminal_ofReal (b := b) (z := z) hw)).symm
  have h := compositePanelRule_error_tight (by norm_num : (0:ℝ) ≤ 10)
    (by positivity : (0:ℝ) ≤ 10^16) (by decide : 0 < entropyPanelsW33)
    (slopeTerminal_continuous hw) hx
  convert h using 1 <;> norm_num [slopeTerminalRuleW33]

#print axioms slopeDisk_bound
#print axioms slopeTerminalRule_error
end
end MathProofs.SequentialRobustLearning.SlopeEntropyQuadratureW33
