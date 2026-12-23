import MathProofs.SequentialGaussianGapShortTransfer

open scoped Topology
open Set Complex Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure OnShortGapDisk (u z : ℂ) : Prop where
  norm_u : ‖u‖ ≤ 15/14
  im_u : |u.im| ≤ 1/14
  im_z : |z.im| ≤ 4/9
  axis : (u.im = 0 ∧ ‖u‖ ≤ 1) ∨ (z.im = 0 ∧ ‖z‖ ≤ 6)

private theorem shortGapDisk_time {u : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 (6))
    (h : u ∈ Metric.closedBall (x:ℂ) (1/14)) : OnShortGapDisk u y := by
  have hd : ‖u-(x:ℂ)‖ ≤ 1/14 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using h
  refine ⟨?_,?_,by norm_num,Or.inr ⟨by simp,?_⟩⟩
  · calc
      _ = ‖u-(x:ℂ)+(x:ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-(x:ℂ)‖+‖(x:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; linarith only [hd,hx.2]
  · have H : |u.im| ≤ ‖u-(x:ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (u-(x:ℂ))
    exact H.trans hd
  · simpa [abs_of_nonneg hy.1] using hy.2

private theorem shortGapDisk_observation {z : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (h : z ∈ Metric.closedBall (y:ℂ) (4/9)) : OnShortGapDisk x z := by
  have hd : ‖z-(y:ℂ)‖ ≤ 4/9 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using h
  refine ⟨?_,by simp,?_,Or.inl ⟨by simp,?_⟩⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; linarith only [hx.2]
  · have H : |z.im| ≤ ‖z-(y:ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (z-(y:ℂ))
    exact H.trans hd
  · simpa [abs_of_nonneg hx.1] using hx.2

private theorem shortGapDisk_arg {u z : ℂ} {b : ℝ} (h : OnShortGapDisk u z) (hb : |b| ≤ 9/4) :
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

private theorem shortGapDisk_phase {u z : ℂ} {b : ℝ} (h : OnShortGapDisk u z) (hb : |b| ≤ 9/4) :
    |(((b:ℂ)^2*u^2/2)).im| ≤ 1 := by
  rw [Complex.div_ofNat_im,←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  rw [show (u^2).im = u.re*u.im + u.im*u.re by rw [pow_two,Complex.mul_im],
    show b^2*(u.re*u.im+u.im*u.re)/2 = b^2*u.re*u.im by ring,abs_mul,abs_mul,abs_pow]
  have hP := pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hR := (Complex.abs_re_le_norm u).trans h.norm_u
  exact (mul_le_mul (mul_le_mul hP hR (abs_nonneg _) (by norm_num))
    h.im_u (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem shortGapDisk_denominator {u z : ℂ} {b w : ℝ} (h : OnShortGapDisk u z)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    (2:ℂ)*(Complex.cosh ((b:ℂ)*u*z)+(1-(w:ℂ))/(w:ℂ)*Complex.exp ((b:ℂ)^2*u^2/2)) ≠ 0 := by
  have hc : 0 ≤ (1-w)/w := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
  simpa only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using
    forecast_complex_denominator_nonzero (shortGapDisk_arg h hb) (shortGapDisk_phase h hb) hc

private theorem shortGapDisk_phi {z : ℂ} (hz : |z.im| ≤ 1) : ‖complexPhi z‖ ≤ 1 := by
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

private theorem shortGapDisk_shift {u z : ℂ} {a : ℝ} (h : OnShortGapDisk u z)
    (ha : |a| ≤ 9/4) :
    |(z-(a:ℂ)*u).im| ≤ 1 ∧ |(z+(a:ℂ)*u).im| ≤ 1 := by
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  rcases h.axis with ⟨hu,_⟩|⟨hz,_⟩
  · simpa [hu] using And.intro (h.im_z.trans (by norm_num : (4/9:ℝ) ≤ 1))
      (h.im_z.trans (by norm_num : (4/9:ℝ) ≤ 1))
  · rw [hz,zero_sub,zero_add,abs_neg,abs_mul]
    have H := (mul_le_mul ha h.im_u (abs_nonneg _) (by norm_num)).trans
      (by norm_num : (9/4:ℝ)*(1/14) ≤ 1)
    exact ⟨H,H⟩

private theorem shortGapDisk_kernel_norm {u z : ℂ} {a b w : ℝ} (h : OnShortGapDisk u z)
    (ha : |a| ≤ 9/4) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    ‖complexAppendixKernel 0 (a:ℂ) (b:ℂ) (w:ℂ) u z‖ ≤ 18 := by
  let T := Complex.sinh ((a:ℂ)*u*z)/Complex.cosh ((a:ℂ)*u*z)
  let d := complexForecast (b:ℂ) (w:ℂ) u z
  have hd : ‖d‖ ≤ 1 := by
    have hc : 0 ≤ (1-w)/w := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
    have H := complex_forecast_norm_le_one (shortGapDisk_arg h hb) (shortGapDisk_phase h hb) hc
    simpa only [d,complexForecast,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using H
  have hT : ‖T‖ ≤ 2 := by
    unfold T
    rw [←Complex.tanh_eq_sinh_div_cosh]
    exact complex_tanh_norm_le_two (shortGapDisk_arg h ha)
  have hD : ‖T/2-d‖ ≤ 2 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith only [hT,hd]
  obtain ⟨hp,hn⟩ := shortGapDisk_shift h ha
  have hP := shortGapDisk_phi hp
  have hN := shortGapDisk_phi hn
  have hSum : ‖complexPhi (z-(a:ℂ)*u)+complexPhi (z+(a:ℂ)*u)‖ ≤ 2 :=
    (norm_add_le ..).trans (by linarith only [hP,hN])
  have hU := h.norm_u
  change ‖2*u*(complexPhi (z-(a:ℂ)*u)+complexPhi (z+(a:ℂ)*u))*(T/2-d)^2‖ ≤ _
  simp only [norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (2:ℝ)*(15/14)*2*2^2 := by gcongr
    _ ≤ _ := by norm_num

private def complexShortGap (b w u z : ℂ) : ℂ :=
  complexAppendixKernel 0 b b w u z - complexAppendixKernel 0 0 b w u z

private theorem shortGapDisk_gap_norm {u z : ℂ} {b w : ℝ} (h : OnShortGapDisk u z)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    ‖complexShortGap (b:ℂ) (w:ℂ) u z‖ ≤ 36 := by
  unfold complexShortGap
  have h₁ := shortGapDisk_kernel_norm h hb hb hw
  have h₀ := shortGapDisk_kernel_norm (a := 0) h (by norm_num) hb hw
  push_cast at h₀
  exact (norm_sub_le ..).trans (by linarith only [h₁,h₀])

private theorem shortGapSlice_diff {U Z : ℂ → ℂ} {t : ℂ} {b w : ℝ}
    (hu : DifferentiableAt ℂ U t) (hz : DifferentiableAt ℂ Z t)
    (h : OnShortGapDisk (U t) (Z t)) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    DifferentiableAt ℂ (fun x ↦ complexShortGap (b:ℂ) (w:ℂ) (U x) (Z x)) t := by
  unfold complexShortGap
  exact (differentiableAt_complexAppendixKernel 0 hu hz (shortGapDisk_denominator h hb hw)
    (complex_cosh_nonzero_of_im (shortGapDisk_arg h hb))).sub
    (differentiableAt_complexAppendixKernel 0 hu hz (shortGapDisk_denominator h hb hw) (by simp))

private theorem shortGap_ofReal {b w u z : ℝ} (hu : 0 ≤ u) :
    (complexShortGap (b:ℂ) (w:ℂ) (u:ℂ) (z:ℂ)).re = shortGapKernel b w u z := by
  unfold complexShortGap shortGapKernel
  rw [complexAppendixKernel_ofReal 0 b b w u z hu,
    show (0:ℂ) = ((0:ℝ):ℂ) by push_cast; rfl,
    complexAppendixKernel_ofReal 0 0 b w u z hu]
  simp

abbrev shortGapPanelsTime := 16
abbrev shortGapPanelsObs := 16

def shortGapRule (b w : ℝ) : ℝ :=
  compositePanelRule 0 1 shortGapPanelsTime (fun u ↦
    compositePanelRule 0 (6) shortGapPanelsObs (fun z ↦ shortGapKernel b w u z))

private theorem shortGapPanel_time {b w y : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hy : y ∈ Icc 0 (6))
    {j : ℕ} (hj : j < shortGapPanelsTime) :
    HasPanelExtension (fun x ↦ shortGapKernel b w x y) (panelCenter 0 1 shortGapPanelsTime j)
      (panelStep 0 1 shortGapPanelsTime/2) 36 := by
  let x := panelCenter 0 1 shortGapPanelsTime j
  let F := fun s : ℂ ↦ complexShortGap (b:ℂ) (w:ℂ) s (y:ℂ)
  have hx : x ∈ Icc (0:ℝ) 1 :=
    by simpa using panelNode_mem zero_le_one (by decide : 0 < shortGapPanelsTime) hj (x := 0) (by norm_num)
  refine ⟨1/14,F,by norm_num,by norm_num [panelStep,shortGapPanelsTime],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro s hs
    exact (shortGapSlice_diff differentiableAt_id (differentiableAt_const _)
      (shortGapDisk_time hx hy (Metric.closure_ball_subset_closedBall hs)) hb hw).differentiableWithinAt
  · intro s hs
    exact shortGapDisk_gap_norm (shortGapDisk_time hx hy (Metric.sphere_subset_closedBall hs)) hb hw
  · intro s hs
    have hL := (panelPoint_mem zero_le_one (by decide : 0 < shortGapPanelsTime) hj.le).1
    rw [panelPoint_center] at hL
    exact (shortGap_ofReal (b := b) (w := w) (z := y) (hL.trans hs.1)).symm

private theorem shortGapPanel_obs {b w x : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hx : x ∈ Icc 0 1)
    {j : ℕ} (hj : j < shortGapPanelsObs) :
    HasPanelExtension (fun y ↦ shortGapKernel b w x y) (panelCenter 0 (6) shortGapPanelsObs j)
      (panelStep 0 (6) shortGapPanelsObs/2) 36 := by
  let y := panelCenter 0 (6) shortGapPanelsObs j
  let F := fun s : ℂ ↦ complexShortGap (b:ℂ) (w:ℂ) (x:ℂ) s
  refine ⟨4/9,F,by norm_num,by norm_num [panelStep,shortGapPanelsObs],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro s hs
    exact (shortGapSlice_diff (differentiableAt_const _) differentiableAt_id
      (shortGapDisk_observation hx (Metric.closure_ball_subset_closedBall hs)) hb hw).differentiableWithinAt
  · intro s hs
    exact shortGapDisk_gap_norm (shortGapDisk_observation hx (Metric.sphere_subset_closedBall hs)) hb hw
  · intro s _
    exact (shortGap_ofReal (b := b) (w := w) (z := s) hx.1).symm

theorem shortGapRule_rect_error {b w : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    |(∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..(6), shortGapKernel b w u z) -
      shortGapRule b w| ≤ ((6:ℝ)*36)/10^13 := by
  have h := tensorPanelRule_error (a := 0) (b := 1) (c := 0) (d := 6)
    (nx := shortGapPanelsTime) (ny := shortGapPanelsObs) (Mx := 36) (My := 36)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (shortGapKernel_continuous b w hw) (fun _ hY _ hj ↦ shortGapPanel_time hb hw hY hj)
    (fun _ hX _ hj ↦ shortGapPanel_obs hb hw hX hj)
  convert h using 1 <;> simp [shortGapRule] <;> ring


theorem shortGapRule_full_error {b w : ℝ} (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hw₀ : 10/21 ≤ w) :
    |(J b b w - J 0 b w) - shortGapRule b w| ≤ (6:ℝ)/10^9 + ((6:ℝ)*36)/10^13 :=
  (abs_sub_le _ (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, shortGapKernel b w u z) _).trans
    (add_le_add (gaussianGap_short_rectangle_error hb hw hw₀)
      (shortGapRule_rect_error (by rw [abs_of_nonneg hb.1]; exact hb.2) hw))

#print axioms shortGapRule_rect_error
#print axioms shortGapRule_full_error
end
end MathProofs.SequentialRobustLearning
