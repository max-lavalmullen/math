import MathProofs.SequentialGaussianQuadratureTransfer

/-! The zero-trial kernel does not contain the trial oracle denominator.
Its larger slice disks give a much cheaper rectangle with a checked error. -/
open scoped Topology
open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure OnZeroRiskDisk (u z : ℂ) : Prop where
  norm_u : ‖u‖ ≤ 33/32
  im_u : |u.im| ≤ 1/32
  im_z : |z.im| ≤ 4/9
  axis : (u.im = 0 ∧ ‖u‖ ≤ 1) ∨ (z.im = 0 ∧ ‖z‖ ≤ 14)

private theorem zeroRiskDisk_time {u : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 14)
    (h : u ∈ Metric.closedBall (x:ℂ) (1/32)) : OnZeroRiskDisk u y := by
  have hd : ‖u-(x:ℂ)‖ ≤ 1/32 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using h
  refine ⟨?_,?_,by norm_num,Or.inr ⟨by simp,?_⟩⟩
  · calc
      _ = ‖u-(x:ℂ)+(x:ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-(x:ℂ)‖+‖(x:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; linarith only [hd,hx.2]
  · have H : |u.im| ≤ ‖u-(x:ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (u-(x:ℂ))
    exact H.trans hd
  · simpa [abs_of_nonneg hy.1] using hy.2

private theorem zeroRiskDisk_observation {z : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (h : z ∈ Metric.closedBall (y:ℂ) (4/9)) : OnZeroRiskDisk x z := by
  have hd : ‖z-(y:ℂ)‖ ≤ 4/9 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using h
  refine ⟨?_,by simp,?_,Or.inl ⟨by simp,?_⟩⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; linarith only [hx.2]
  · have H : |z.im| ≤ ‖z-(y:ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (z-(y:ℂ))
    exact H.trans hd
  · simpa [abs_of_nonneg hx.1] using hx.2

private theorem zeroRiskDisk_arg {u z : ℂ} {b : ℝ} (h : OnZeroRiskDisk u z) (hb : |b| ≤ 9/4) :
    |((b:ℂ)*u*z).im| ≤ 1 := by
  have hm : |(u*z).im| ≤ 4/9 := by
    rw [Complex.mul_im]
    rcases h.axis with ⟨hu,hn⟩|⟨hz,hn⟩
    · rw [hu,zero_mul,add_zero,abs_mul]
      exact (mul_le_mul ((Complex.abs_re_le_norm u).trans hn) h.im_z (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    · rw [hz,mul_zero,zero_add,abs_mul]
      exact (mul_le_mul h.im_u ((Complex.abs_re_le_norm z).trans hn) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
  rw [mul_assoc,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
  exact (mul_le_mul hb hm (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem zeroRiskDisk_phase {u z : ℂ} {b : ℝ} (h : OnZeroRiskDisk u z) (hb : |b| ≤ 9/4) :
    |(((b:ℂ)^2*u^2/2)).im| ≤ 1 := by
  rw [Complex.div_ofNat_im,←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  rw [show (u^2).im = u.re*u.im + u.im*u.re by rw [pow_two,Complex.mul_im],
    show b^2*(u.re*u.im+u.im*u.re)/2 = b^2*u.re*u.im by ring,abs_mul,abs_mul,abs_pow]
  have hP := pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hR := (Complex.abs_re_le_norm u).trans h.norm_u
  exact (mul_le_mul (mul_le_mul hP hR (abs_nonneg _) (by norm_num))
    h.im_u (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem zeroRiskDisk_denominator {u z : ℂ} {b w : ℝ} (h : OnZeroRiskDisk u z)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    (2:ℂ)*(Complex.cosh ((b:ℂ)*u*z)+(1-(w:ℂ))/(w:ℂ)*Complex.exp ((b:ℂ)^2*u^2/2)) ≠ 0 := by
  have hc : 0 ≤ (1-w)/w := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
  simpa only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using
    forecast_complex_denominator_nonzero (zeroRiskDisk_arg h hb) (zeroRiskDisk_phase h hb) hc

private theorem zeroRiskDisk_phi {z : ℂ} (hz : |z.im| ≤ 4/9) : ‖complexPhi z‖ ≤ 1 := by
  unfold complexPhi
  rw [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  apply (div_le_one hp).mpr
  have hQ := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hQ
  rw [Complex.div_ofNat_re,Complex.neg_re,pow_two,Complex.mul_re]
  have hE : -(z.re*z.re-z.im*z.im)/2 ≤ (1:ℝ)/2 := by nlinarith only [hQ,sq_nonneg z.re]
  have h2 : Real.exp (1/2) ≤ 2 := by
    have H : (Real.exp (1/2))^2 ≤ (2:ℝ)^2 := by
      rw [pow_two,←Real.exp_add,show (1/2:ℝ)+1/2=1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) H
  exact ((Real.exp_le_exp.mpr hE).trans h2).trans
    (by simpa using Real.sqrt_le_sqrt (show (2:ℝ)^2 ≤ 2*Real.pi by linarith [Real.pi_gt_three]))

private theorem zeroRiskDisk_kernel_norm {u z : ℂ} {b w : ℝ} (h : OnZeroRiskDisk u z)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    ‖complexAppendixKernel 0 0 (b:ℂ) (w:ℂ) u z‖ ≤ 5 := by
  let d := complexForecast (b:ℂ) (w:ℂ) u z
  have hd : ‖d‖ ≤ 1 := by
    have hc : 0 ≤ (1-w)/w := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
    have H := complex_forecast_norm_le_one (zeroRiskDisk_arg h hb) (zeroRiskDisk_phase h hb) hc
    simpa only [d,complexForecast,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using H
  have hφ := zeroRiskDisk_phi h.im_z
  have hK : complexAppendixKernel 0 0 (b:ℂ) (w:ℂ) u z = 4*u*complexPhi z*d^2 := by
    norm_num [complexAppendixKernel,d]
    ring <;> simp
  rw [hK,norm_mul,norm_mul,norm_mul,norm_pow]
  have h4 : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [h4]
  calc
    _ ≤ (4:ℝ)*(33/32)*1*1^2 := by gcongr <;> exact h.norm_u
    _ ≤ _ := by norm_num

private theorem zeroRiskSlice_diff {U Z : ℂ → ℂ} {t : ℂ} {b w : ℝ}
    (hu : DifferentiableAt ℂ U t) (hz : DifferentiableAt ℂ Z t)
    (h : OnZeroRiskDisk (U t) (Z t)) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    DifferentiableAt ℂ (fun x ↦ complexAppendixKernel 0 0 (b:ℂ) (w:ℂ) (U x) (Z x)) t := by
  exact differentiableAt_complexAppendixKernel 0 hu hz (zeroRiskDisk_denominator h hb hw) (by simp)

abbrev zeroPanelsTime := 36
abbrev zeroPanelsObs := 35

def zeroRiskCoarseRule (b w : ℝ) : ℝ :=
  compositePanelRule 0 1 zeroPanelsTime (fun u ↦
    compositePanelRule 0 14 zeroPanelsObs (fun z ↦ realAppendixKernel 0 0 b w u z))

private theorem zeroRiskPanel_time {b w y : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hy : y ∈ Icc 0 14)
    {j : ℕ} (hj : j < zeroPanelsTime) :
    HasPanelExtension (fun x ↦ realAppendixKernel 0 0 b w x y) (panelCenter 0 1 zeroPanelsTime j)
      (panelStep 0 1 zeroPanelsTime/2) 5 := by
  let x := panelCenter 0 1 zeroPanelsTime j
  let F := fun s : ℂ ↦ complexAppendixKernel 0 0 (b:ℂ) (w:ℂ) s (y:ℂ)
  have hx : x ∈ Icc (0:ℝ) 1 :=
    by simpa using panelNode_mem zero_le_one (by decide : 0 < zeroPanelsTime) hj (x := 0) (by norm_num)
  refine ⟨1/32,F,by norm_num,by norm_num [panelStep,zeroPanelsTime],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro s hs
    exact (zeroRiskSlice_diff differentiableAt_id (differentiableAt_const _)
      (zeroRiskDisk_time hx hy (Metric.closure_ball_subset_closedBall hs)) hb hw).differentiableWithinAt
  · intro s hs
    exact zeroRiskDisk_kernel_norm (zeroRiskDisk_time hx hy (Metric.sphere_subset_closedBall hs)) hb hw
  · intro s hs
    have hL := (panelPoint_mem zero_le_one (by decide : 0 < zeroPanelsTime) hj.le).1
    rw [panelPoint_center] at hL
    have H := complexAppendixKernel_ofReal 0 0 b w s y (hL.trans hs.1)
    simpa only [F,Complex.ofReal_re] using (congrArg Complex.re H).symm

private theorem zeroRiskPanel_obs {b w x : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hx : x ∈ Icc 0 1)
    {j : ℕ} (hj : j < zeroPanelsObs) :
    HasPanelExtension (fun y ↦ realAppendixKernel 0 0 b w x y) (panelCenter 0 14 zeroPanelsObs j)
      (panelStep 0 14 zeroPanelsObs/2) 5 := by
  let y := panelCenter 0 14 zeroPanelsObs j
  let F := fun s : ℂ ↦ complexAppendixKernel 0 0 (b:ℂ) (w:ℂ) (x:ℂ) s
  refine ⟨4/9,F,by norm_num,by norm_num [panelStep,zeroPanelsObs],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro s hs
    exact (zeroRiskSlice_diff (differentiableAt_const _) differentiableAt_id
      (zeroRiskDisk_observation hx (Metric.closure_ball_subset_closedBall hs)) hb hw).differentiableWithinAt
  · intro s hs
    exact zeroRiskDisk_kernel_norm (zeroRiskDisk_observation hx (Metric.sphere_subset_closedBall hs)) hb hw
  · intro s _
    have H := complexAppendixKernel_ofReal 0 0 b w x s hx.1
    simpa only [F,Complex.ofReal_re] using (congrArg Complex.re H).symm

theorem zeroRiskCoarseRule_rect_error {b w : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    |(∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..14, realAppendixKernel 0 0 b w u z) -
      zeroRiskCoarseRule b w| ≤ (70:ℝ)/10^13 := by
  have h := tensorPanelRule_error (a := 0) (b := 1) (c := 0) (d := 14)
    (nx := zeroPanelsTime) (ny := zeroPanelsObs) (Mx := 5) (My := 5)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (continuous_realAppendixKernel 0 0 b w hw) (fun _ hY _ hj ↦ zeroRiskPanel_time hb hw hY hj)
    (fun _ hX _ hj ↦ zeroRiskPanel_obs hb hw hX hj)
  convert h using 1 <;> simp [zeroRiskCoarseRule] <;> ring

theorem zeroRiskCoarseRule_full_error {b w : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    |J 0 b w - zeroRiskCoarseRule b w| ≤ (986:ℝ)/10^13 := by
  let I := ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..14, realAppendixKernel 0 0 b w u z
  let Q := appendixRectRule 0 0 b w
  have h₁ := appendix_jet_full_error 0 (by norm_num : |(0:ℝ)| ≤ 11/2) hb hw
  have h₂ := appendixRectRule_error 0 (by norm_num : |(0:ℝ)| ≤ 11/2) hb hw
  have h₃ := zeroRiskCoarseRule_rect_error hb hw
  have h₁' : |J 0 b w-Q| ≤ (468:ℝ)/10^13 := by
    norm_num [Q,integratedSaddleJet_zero_eq_J 0 b w hw,appendixKernelModulus] at h₁ ⊢
    exact h₁
  have h₂' : |Q-I| ≤ (448:ℝ)/10^13 := by
    rw [abs_sub_comm]
    norm_num [I,Q,appendixKernelModulus] at h₂ ⊢
    exact h₂
  have h₃' : |I-zeroRiskCoarseRule b w| ≤ (70:ℝ)/10^13 := h₃
  have h := (abs_sub_le (J 0 b w) Q (zeroRiskCoarseRule b w)).trans
    (add_le_add h₁' ((abs_sub_le Q I (zeroRiskCoarseRule b w)).trans (add_le_add h₂' h₃')))
  linarith only [h]

#print axioms zeroRiskCoarseRule_rect_error
#print axioms zeroRiskCoarseRule_full_error
end
end MathProofs.SequentialRobustLearning
