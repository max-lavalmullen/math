import MathProofs.SequentialEntropyQuadratureW33
import MathProofs.SequentialEntropyWeightTransferW34

open scoped Topology NNReal
open Set MeasureTheory Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2500000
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


private theorem complexGapLike_ofReal (b z : ℝ) :
    complexGapLike b z = (gapLikelihood b 1 z : ℂ) := by
  simp [complexGapLike,gapLikelihood,Complex.ofReal_mul,Complex.ofReal_cosh]


def complexEntropyWeightDensity (b w : ℝ) (z : ℂ) : ℂ :=
  let L := complexGapLike b z
  complexPhi z*(L-1)^2/complexGapMix w L

private theorem entropyWeightDisk_phi {c : ℝ} {z : ℂ} (hc : c ∈ Icc 0 10)
    (hz : z ∈ Metric.closedBall (c:ℂ) (1/4)) :
    ‖complexPhi z‖ ≤ 3 := by
  obtain ⟨_,hi⟩ := entropyDisk_component_bounds hc hz
  have hm := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hm
  have hr : 1 ≤ Real.sqrt (2*Real.pi) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  unfold complexPhi
  rw [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.div_ofNat_re,Complex.neg_re,pow_two,Complex.mul_re]
  refine (div_le_self (Real.exp_pos _).le hr).trans ?_
  exact (Real.exp_le_exp.mpr (by nlinarith only [hm,sq_nonneg z.re] :
    -(z.re*z.re-z.im*z.im)/2 ≤ 1)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

theorem entropyWeightDisk_bound {b w c : ℝ} {z : ℂ} (hb : b ∈ Icc 0 (9/4))
    (hw : w ∈ Ioo 0 1) (hw₀ : 10/21 ≤ w) (hw₁ : w ≤ 1/2)
    (hc : c ∈ Icc 0 10) (hz : z ∈ Metric.closedBall (c:ℂ) (1/4)) :
    ‖complexEntropyWeightDensity b w z‖ ≤ (10:ℝ)^14 := by
  let L := complexGapLike b z
  let M := complexGapMix w L
  obtain ⟨hL,hLn⟩ := entropyDisk_L_bounds hb hc hz
  obtain ⟨hM,_⟩ := entropyDisk_M_bounds hw hw₁ hL hLn
  have hMn : (1:ℝ)/2 ≤ ‖M‖ := hM.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hm : M ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hMn)
  have hW : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.1.ne'
  have eq : complexEntropyWeightDensity b w z =
      complexPhi z * ((L-1)-(L-1)/M)/(w:ℂ) := by
    change complexPhi z*(L-1)^2/M = _
    field_simp [hm,hW]
    unfold M complexGapMix
    ring
  rw [eq,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw.1]
  have hD : ‖L-1‖ ≤ 1+(3:ℝ)^24 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one]
    linarith only [hLn]
  have hQ : ‖(L-1)/M‖ ≤ 2*(1+(3:ℝ)^24) := by
    rw [norm_div]
    exact (div_le_div₀ (by positivity) hD (by norm_num) hMn).trans_eq (by ring)
  apply (div_le_iff₀ hw.1).mpr
  refine (mul_le_mul (entropyWeightDisk_phi hc hz) (norm_sub_le _ _)
    (norm_nonneg _) (by norm_num)).trans ?_
  norm_num at hD hQ hw₀ ⊢
  linarith only [hD,hQ,hw₀]

private theorem complexEntropyWeight_ofReal (b w z : ℝ) :
    complexEntropyWeightDensity b w z = (entropyWeightDensity b w z : ℂ) := by
  simp [complexEntropyWeightDensity,complexPhi_ofReal,complexGapLike_ofReal,
    complexGapMix,entropyWeightDensity,gapMix]

private theorem entropyWeightDisk_diff {b w c : ℝ} (hb : b ∈ Icc 0 (9/4))
    (hw : w ∈ Ioo 0 1) (hw₁ : w ≤ 1/2) (hc : c ∈ Icc 0 10) :
    DiffContOnCl ℂ (complexEntropyWeightDensity b w) (Metric.ball (c:ℂ) (1/4)) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hz' := Metric.closure_ball_subset_closedBall hz
  obtain ⟨hL,hLn⟩ := entropyDisk_L_bounds hb hc hz'
  obtain ⟨hM,_⟩ := entropyDisk_M_bounds hw hw₁ hL hLn
  have hLd : Differentiable ℂ (complexGapLike b) := by unfold complexGapLike; fun_prop
  have hMd : Differentiable ℂ (fun x ↦ complexGapMix w (complexGapLike b x)) := by
    unfold complexGapMix
    fun_prop
  have hPhi : Differentiable ℂ complexPhi := by
    unfold complexPhi
    apply (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-z^2/2))).div_const
  have hm : complexGapMix w (complexGapLike b z) ≠ 0 := by
    intro he
    rw [he,Complex.zero_re] at hM
    norm_num at hM
  exact (((hPhi.differentiableAt).mul ((hLd.differentiableAt.sub_const 1).pow 2)).div
      hMd.differentiableAt hm).differentiableWithinAt

def entropyWeightRuleW34 (b w : ℝ) : ℝ :=
  compositePanelRule 0 10 100 (entropyWeightDensity b w)

theorem entropyWeightRule_error {b w : ℝ} (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hw₀ : 10/21 ≤ w) (hw₁ : w ≤ 1/2) :
    |(∫ z in (0:ℝ)..10, entropyWeightDensity b w z)-entropyWeightRuleW34 b w| ≤ (1:ℝ)/10^9 := by
  let L := gapLikelihood b 1
  have hL : Continuous L := by unfold L gapLikelihood; fun_prop
  have hp : Continuous phi := continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_phi z).continuousAt
  have hM : Continuous (fun z ↦ gapMix w (L z)) := by unfold gapMix; fun_prop
  have hCont : Continuous (entropyWeightDensity b w) :=
    (hp.mul ((hL.sub continuous_const).pow 2)).div hM (fun z ↦
      (gapMix_pos hw (gapLikelihood_pos b 1 z)).ne')
  have hx (j : ℕ) (hj : j < 100) :
      HasTightPanelExtension (entropyWeightDensity b w) (panelCenter 0 10 100 j)
        (panelStep 0 10 100/2) (10^14) := by
    have hc : panelCenter (0:ℝ) 10 100 j ∈ Icc 0 10 := by
      simpa using (panelNode_mem (by norm_num : (0:ℝ) ≤ 10) (by decide) hj
        (x:=0) (by norm_num))
    refine ⟨1/4,complexEntropyWeightDensity b w,by norm_num,by norm_num [panelStep],
      entropyWeightDisk_diff hb hw hw₁ hc,?_,?_⟩
    · intro z hz
      exact entropyWeightDisk_bound hb hw hw₀ hw₁ hc (Metric.sphere_subset_closedBall hz)
    · intro z _
      simpa using (congrArg Complex.re (complexEntropyWeight_ofReal b w z)).symm
  exact (compositePanelRule_error_tight (by norm_num : (0:ℝ) ≤ 10)
    (by positivity : (0:ℝ) ≤ 10^14) (by decide : 0 < 100) hCont hx).trans (by norm_num)

theorem entropyWeightRule_prefix_error {b w : ℝ} (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hw₀ : 10/21 ≤ w) (hw₁ : w ≤ 1/2) :
    |(∫ z in (0:ℝ)..(26/5), entropyWeightDensity b w z)-compositePanelRule 0 (26/5) 52 (entropyWeightDensity b w)| ≤ (1:ℝ)/10^9 := by
  let L := gapLikelihood b 1
  have hL : Continuous L := by unfold L gapLikelihood; fun_prop
  have hp : Continuous phi := continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_phi z).continuousAt
  have hM : Continuous (fun z ↦ gapMix w (L z)) := by unfold gapMix; fun_prop
  have hCont : Continuous (entropyWeightDensity b w) :=
    (hp.mul ((hL.sub continuous_const).pow 2)).div hM (fun z ↦
      (gapMix_pos hw (gapLikelihood_pos b 1 z)).ne')
  have hx (j : ℕ) (hj : j < 52) :
      HasTightPanelExtension (entropyWeightDensity b w) (panelCenter 0 (26/5) 52 j)
        (panelStep 0 (26/5) 52/2) (10^14) := by
    have hci : panelCenter (0:ℝ) (26/5) 52 j ∈ Icc 0 (26/5) := by
      simpa using (panelNode_mem (by norm_num : (0:ℝ) ≤ 26/5) (by decide) hj
        (x:=0) (by norm_num))
    have hc : panelCenter (0:ℝ) (26/5) 52 j ∈ Icc 0 10 := ⟨hci.1,
      hci.2.trans (by norm_num)⟩
    refine ⟨1/4,complexEntropyWeightDensity b w,by norm_num,by norm_num [panelStep],
      entropyWeightDisk_diff hb hw hw₁ hc,?_,?_⟩
    · intro z hz
      exact entropyWeightDisk_bound hb hw hw₀ hw₁ hc (Metric.sphere_subset_closedBall hz)
    · intro z _
      simpa using (congrArg Complex.re (complexEntropyWeight_ofReal b w z)).symm
  exact (compositePanelRule_error_tight (by norm_num : (0:ℝ) ≤ 26/5)
    (by positivity : (0:ℝ) ≤ 10^14) (by decide : 0 < 52) hCont hx).trans (by norm_num)

#print axioms entropyWeightRule_error
end
end MathProofs.SequentialRobustLearning
