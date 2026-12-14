import MathProofs.SequentialGaussianSlopeShortTransfer

open scoped Topology
open Set Complex Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1300000

structure OnShortSlopeDisk (u z : ℂ) : Prop where
  norm_u : ‖u‖ ≤ 15/14
  im_u : |u.im| ≤ 1/14
  norm_z : ‖z‖ ≤ 58/9
  im_z : |z.im| ≤ 4/9
  axis : (u.im = 0 ∧ ‖u‖ ≤ 1) ∨ (z.im = 0 ∧ ‖z‖ ≤ 6)

private theorem shortSlopeDisk_time {u : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 (6))
    (h : u ∈ Metric.closedBall (x:ℂ) (1/14)) : OnShortSlopeDisk u y := by
  have hd : ‖u-(x:ℂ)‖ ≤ 1/14 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using h
  refine ⟨?_,?_,?_,by norm_num,Or.inr ⟨by simp,?_⟩⟩
  · calc
      _ = ‖u-(x:ℂ)+(x:ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-(x:ℂ)‖+‖(x:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; linarith only [hd,hx.2]
  · have H : |u.im| ≤ ‖u-(x:ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (u-(x:ℂ))
    exact H.trans hd
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]; linarith only [hy.2]
  · simpa [abs_of_nonneg hy.1] using hy.2

private theorem shortSlopeDisk_observation {z : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 6) (h : z ∈ Metric.closedBall (y:ℂ) (4/9)) : OnShortSlopeDisk x z := by
  have hd : ‖z-(y:ℂ)‖ ≤ 4/9 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using h
  refine ⟨?_,by simp,?_,?_,Or.inl ⟨by simp,?_⟩⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; linarith only [hx.2]
  · calc
      _ = ‖z-(y:ℂ)+(y:ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-(y:ℂ)‖+‖(y:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]; linarith only [hd,hy.2]
  · have H : |z.im| ≤ ‖z-(y:ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (z-(y:ℂ))
    exact H.trans hd
  · simpa [abs_of_nonneg hx.1] using hx.2

private theorem shortSlopeDisk_arg {u z : ℂ} {b : ℝ} (h : OnShortSlopeDisk u z) (hb : |b| ≤ 9/4) :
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

private theorem shortSlopeDisk_phase {u z : ℂ} {b : ℝ} (h : OnShortSlopeDisk u z) (hb : |b| ≤ 9/4) :
    |(((b:ℂ)^2*u^2/2)).im| ≤ 1 := by
  rw [Complex.div_ofNat_im,←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  rw [show (u^2).im = u.re*u.im + u.im*u.re by rw [pow_two,Complex.mul_im],
    show b^2*(u.re*u.im+u.im*u.re)/2 = b^2*u.re*u.im by ring,abs_mul,abs_mul,abs_pow]
  have hP := pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hR := (Complex.abs_re_le_norm u).trans h.norm_u
  exact (mul_le_mul (mul_le_mul hP hR (abs_nonneg _) (by norm_num))
    h.im_u (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem shortSlopeDisk_denominator {u z : ℂ} {b w : ℝ} (h : OnShortSlopeDisk u z)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    (2:ℂ)*(Complex.cosh ((b:ℂ)*u*z)+(1-(w:ℂ))/(w:ℂ)*Complex.exp ((b:ℂ)^2*u^2/2)) ≠ 0 := by
  have hc : 0 ≤ (1-w)/w := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
  simpa only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using
    forecast_complex_denominator_nonzero (shortSlopeDisk_arg h hb) (shortSlopeDisk_phase h hb) hc

private theorem shortSlopeDisk_phi {z : ℂ} (hz : |z.im| ≤ 1) : ‖complexPhi z‖ ≤ 1 := by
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

private theorem shortSlopeDisk_shift {u z : ℂ} {a : ℝ} (h : OnShortSlopeDisk u z)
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

private theorem shortSlopeDisk_kernel_norm {u z : ℂ} {a b w : ℝ} (h : OnShortSlopeDisk u z)
    (ha : |a| ≤ 9/4) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    ‖complexAppendixKernel 1 (a:ℂ) (b:ℂ) (w:ℂ) u z‖ ≤ 2600 := by
  let p := complexPhi (z-(a:ℂ)*u)
  let n := complexPhi (z+(a:ℂ)*u)
  let k := (a:ℂ)*u*z
  let C := Complex.cosh k
  let T := Complex.sinh k/C
  let d := complexForecast (b:ℂ) (w:ℂ) u z
  let D := T/2-d
  let D₁ := u*z/(2*C^2)
  let K₀ := p+n
  let K₁ := u*((z-(a:ℂ)*u)*p-(z+(a:ℂ)*u)*n)
  have hU : ‖u‖ ≤ 2 := h.norm_u.trans (by norm_num)
  have hAZ : ‖(a:ℂ)*u‖ ≤ (9/4)*(15/14) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ha h.norm_u (norm_nonneg _) (by norm_num)
  have hUZ : ‖u‖*‖z‖ ≤ 20 := by
    calc
      _ ≤ (15/14)*(58/9) := mul_le_mul h.norm_u h.norm_z (norm_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have hUZ' : ‖u*z‖ ≤ 20 := by simpa only [norm_mul] using hUZ
  have hP : ‖z-(a:ℂ)*u‖ ≤ 20 := (norm_sub_le ..).trans (by linarith only [h.norm_z,hAZ])
  have hN : ‖z+(a:ℂ)*u‖ ≤ 20 := (norm_add_le ..).trans (by linarith only [h.norm_z,hAZ])
  obtain ⟨hp,hn⟩ := shortSlopeDisk_shift h ha
  have hp' : ‖p‖ ≤ 1 := shortSlopeDisk_phi hp
  have hn' : ‖n‖ ≤ 1 := shortSlopeDisk_phi hn
  have hT : ‖T‖ ≤ 2 := by
    dsimp [T,C]
    rw [←Complex.tanh_eq_sinh_div_cosh]
    exact complex_tanh_norm_le_two (shortSlopeDisk_arg h ha)
  have hC : ‖(C^2)⁻¹‖ ≤ 4 := complex_cosh_inv_sq_norm_le_four (shortSlopeDisk_arg h ha)
  have hD' : ‖d‖ ≤ 1 := by
    have hW : 0 ≤ (1-w)/w := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
    have H := complex_forecast_norm_le_one (shortSlopeDisk_arg h hb)
      (shortSlopeDisk_phase h hb) hW
    simpa only [d,complexForecast,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using H
  have hD : ‖D‖ ≤ 2 := by
    unfold D
    refine (norm_sub_le ..).trans ?_
    rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith only [hT,hD']
  have hD1 : ‖D₁‖ ≤ 40 := by
    unfold D₁
    rw [div_eq_mul_inv, mul_inv_rev, norm_mul (u*z), norm_mul ((C^2)⁻¹),
      norm_inv (2:ℂ),show ‖(2:ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ (20:ℝ)*(4*2⁻¹) := by gcongr
      _ = _ := by norm_num
  have hK0 : ‖K₀‖ ≤ 2 := (norm_add_le ..).trans (by linarith only [hp',hn'])
  have hK1 : ‖K₁‖ ≤ 80 := by
    unfold K₁
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _)).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (2:ℝ)*(20*1+20*1) := by gcongr
      _ = _ := by norm_num
  change ‖2*u*(K₁*D^2+2*K₀*D*D₁)‖ ≤ 2600
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
  simp only [norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (2:ℝ)*2*(80*2^2+2*2*2*40) := by gcongr
    _ ≤ _ := by norm_num

def shortSlopeKernel (b w u z : ℝ) : ℝ := realAppendixKernel 1 b b w u z
theorem shortSlopeKernel_continuous (b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ shortSlopeKernel b w p.1 p.2) :=
  continuous_realAppendixKernel 1 b b w hw

abbrev shortSlopePanelsTime := 16
abbrev shortSlopePanelsObs := 16

def shortSlopeRule (b w : ℝ) : ℝ :=
  compositePanelRule 0 1 shortSlopePanelsTime (fun u ↦
    compositePanelRule 0 (6) shortSlopePanelsObs (fun z ↦ shortSlopeKernel b w u z))

private theorem shortSlopePanel_time {b w y : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hy : y ∈ Icc 0 (6))
    {j : ℕ} (hj : j < shortSlopePanelsTime) :
    HasPanelExtension (fun x ↦ shortSlopeKernel b w x y) (panelCenter 0 1 shortSlopePanelsTime j)
      (panelStep 0 1 shortSlopePanelsTime/2) 2600 := by
  let x := panelCenter 0 1 shortSlopePanelsTime j
  let F := fun s : ℂ ↦ complexAppendixKernel 1 (b:ℂ) (b:ℂ) (w:ℂ) s (y:ℂ)
  have hx : x ∈ Icc (0:ℝ) 1 :=
    by simpa using panelNode_mem zero_le_one (by decide : 0 < shortSlopePanelsTime) hj (x := 0) (by norm_num)
  refine ⟨1/14,F,by norm_num,by norm_num [panelStep,shortSlopePanelsTime],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro s hs
    exact (differentiableAt_complexAppendixKernel 1 differentiableAt_id (differentiableAt_const _)
      (shortSlopeDisk_denominator (shortSlopeDisk_time hx hy (Metric.closure_ball_subset_closedBall hs)) hb hw)
      (complex_cosh_nonzero_of_im (shortSlopeDisk_arg (shortSlopeDisk_time hx hy (Metric.closure_ball_subset_closedBall hs)) hb))).differentiableWithinAt
  · intro s hs
    exact shortSlopeDisk_kernel_norm (shortSlopeDisk_time hx hy (Metric.sphere_subset_closedBall hs)) hb hb hw
  · intro s hs
    have hL := (panelPoint_mem zero_le_one (by decide : 0 < shortSlopePanelsTime) hj.le).1
    rw [panelPoint_center] at hL
    simpa [shortSlopeKernel,F] using (congrArg Complex.re (complexAppendixKernel_ofReal 1 b b w s y (hL.trans hs.1))).symm

private theorem shortSlopePanel_obs {b w x : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hx : x ∈ Icc 0 1)
    {j : ℕ} (hj : j < shortSlopePanelsObs) :
    HasPanelExtension (fun y ↦ shortSlopeKernel b w x y) (panelCenter 0 (6) shortSlopePanelsObs j)
      (panelStep 0 (6) shortSlopePanelsObs/2) 2600 := by
  let y := panelCenter 0 (6) shortSlopePanelsObs j
  have hy : y ∈ Icc (0:ℝ) 6 :=
    by simpa using (panelNode_mem (by norm_num : (0:ℝ) ≤ 6)
      (by decide : 0 < shortSlopePanelsObs) hj (x := 0) (by norm_num))
  let F := fun s : ℂ ↦ complexAppendixKernel 1 (b:ℂ) (b:ℂ) (w:ℂ) (x:ℂ) s
  refine ⟨4/9,F,by norm_num,by norm_num [panelStep,shortSlopePanelsObs],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro s hs
    exact (differentiableAt_complexAppendixKernel 1 (differentiableAt_const _) differentiableAt_id
      (shortSlopeDisk_denominator (shortSlopeDisk_observation hx hy (Metric.closure_ball_subset_closedBall hs)) hb hw)
      (complex_cosh_nonzero_of_im (shortSlopeDisk_arg (shortSlopeDisk_observation hx hy (Metric.closure_ball_subset_closedBall hs)) hb))).differentiableWithinAt
  · intro s hs
    exact shortSlopeDisk_kernel_norm (shortSlopeDisk_observation hx hy (Metric.sphere_subset_closedBall hs)) hb hb hw
  · intro s _
    simpa [shortSlopeKernel,F] using (congrArg Complex.re (complexAppendixKernel_ofReal 1 b b w x s hx.1)).symm

theorem shortSlopeRule_rect_error {b w : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    |(∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..(6), shortSlopeKernel b w u z) -
      shortSlopeRule b w| ≤ ((6:ℝ)*2600)/10^13 := by
  have h := tensorPanelRule_error (a := 0) (b := 1) (c := 0) (d := 6)
    (nx := shortSlopePanelsTime) (ny := shortSlopePanelsObs) (Mx := 2600) (My := 2600)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (shortSlopeKernel_continuous b w hw) (fun _ hY _ hj ↦ shortSlopePanel_time hb hw hY hj)
    (fun _ hX _ hj ↦ shortSlopePanel_obs hb hw hX hj)
  convert h using 1 <;> simp [shortSlopeRule] <;> ring


theorem shortSlopeRule_full_error {b w : ℝ} (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hw₀ : 10/21 ≤ w) :
    |integratedSaddleJet 1 b b w - shortSlopeRule b w| ≤ (6:ℝ)/10^8 + ((6:ℝ)*2600)/10^13 :=
  (abs_sub_le _ (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, shortSlopeKernel b w u z) _).trans
    (add_le_add (gaussianSlope_short_rectangle_error hb hw hw₀)
      (shortSlopeRule_rect_error (by rw [abs_of_nonneg hb.1]; exact hb.2) hw))


#print axioms shortSlopeRule_rect_error
#print axioms shortSlopeRule_full_error
end
end MathProofs.SequentialRobustLearning
