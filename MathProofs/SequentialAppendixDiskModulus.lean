import MathProofs.SequentialAppendixDiskGeometry

/-! Uniform complex disk moduli for the exact quadrature integrands. -/
open scoped Topology
open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1000000

def appendixKernelModulus (i : Fin 4) : ℝ :=
  if i = 0 then 32 else if i = 1 then 2600 else if i = 2 then 300000 else 18

theorem appendixKernelModulus_nonneg (i : Fin 4) : 0 ≤ appendixKernelModulus i := by
  unfold appendixKernelModulus
  split_ifs <;> norm_num

theorem appendixDisk_kernel_norm {a b w : ℝ} (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4)
    (hw : w ∈ Ioo 0 1) (i : Fin 4) {u z : ℂ} (h : OnAppendixDisk u z) :
    ‖complexAppendixKernel i a b w u z‖ ≤ appendixKernelModulus i := by
  let p := complexPhi (z-(a:ℂ)*u)
  let n := complexPhi (z+(a:ℂ)*u)
  let k := (a:ℂ)*u*z
  let C := Complex.cosh k
  let T := Complex.sinh k/C
  let d := complexForecast (b:ℂ) (w:ℂ) u z
  let D := T/2-d
  let D₁ := u*z/(2*C^2)
  let D₂ := -((u*z)^2)*T/C^2
  let K₀ := p+n
  let K₁ := u*((z-(a:ℂ)*u)*p-(z+(a:ℂ)*u)*n)
  let K₂ := u^2 * (((z-(a:ℂ)*u)^2-1)*p+((z+(a:ℂ)*u)^2-1)*n)
  have hU : ‖u‖ ≤ 2 := h.norm_u.trans (by norm_num)
  obtain ⟨hUZ,hP,hN⟩ := appendixDisk_norm_products ha h
  obtain ⟨hp,hn⟩ := appendixDisk_shift_im ha h
  have hp' : ‖p‖ ≤ 1 := complexPhi_norm_le_one_of_im hp
  have hn' : ‖n‖ ≤ 1 := complexPhi_norm_le_one_of_im hn
  have hT : ‖T‖ ≤ 2 := by
    dsimp [T,C]
    rw [←Complex.tanh_eq_sinh_div_cosh]
    exact complex_tanh_norm_le_two (appendixDisk_arg_im ha h)
  have hC : ‖(C^2)⁻¹‖ ≤ 4 := complex_cosh_inv_sq_norm_le_four (appendixDisk_arg_im ha h)
  have hD' : ‖d‖ ≤ 1 := by
    have hW : 0 ≤ (1-w)/w := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
    have H := complex_forecast_norm_le_one (appendixDisk_arg_im (hb.trans (by norm_num)) h)
      (appendixDisk_phase_im hb h) hW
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
  have hD2 : ‖D₂‖ ≤ 3200 := by
    unfold D₂
    rw [div_eq_mul_inv,norm_mul,norm_mul,norm_neg,norm_pow]
    calc
      _ ≤ (20:ℝ)^2*2*4 := by gcongr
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
  have hK2 : ‖K₂‖ ≤ 3208 := by
    unfold K₂
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [norm_mul,norm_mul]
    have h1 : ‖(z-(a:ℂ)*u)^2-1‖ ≤ 401 := by
      refine (norm_sub_le ..).trans ?_
      rw [norm_pow,norm_one]
      have H := pow_le_pow_left₀ (norm_nonneg _) hP 2
      linarith only [H]
    have h2 : ‖(z+(a:ℂ)*u)^2-1‖ ≤ 401 := by
      refine (norm_sub_le ..).trans ?_
      rw [norm_pow,norm_one]
      have H := pow_le_pow_left₀ (norm_nonneg _) hN 2
      linarith only [H]
    calc
      _ ≤ (2:ℝ)^2*(401*1+401*1) := by gcongr
      _ = _ := by norm_num
  unfold complexAppendixKernel appendixKernelModulus
  split_ifs
  · change ‖2*u*K₀*D^2‖ ≤ 32
    simp only [norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ (2:ℝ)*2*2*2^2 := by gcongr
      _ = _ := by norm_num
  · change ‖2*u*(K₁*D^2+2*K₀*D*D₁)‖ ≤ 2600
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
    simp only [norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ (2:ℝ)*2*(80*2^2+2*2*2*40) := by gcongr
      _ ≤ _ := by norm_num
  · change ‖2*u*(K₂*D^2+4*K₁*D*D₁+2*K₀*(D₁^2+D*D₂))‖ ≤ 300000
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    have hN : ‖D₁^2+D*D₂‖ ≤ 40^2+2*3200 := by
      refine (norm_add_le ..).trans ?_
      simp only [norm_pow,norm_mul]
      gcongr
    have hN' : ‖K₂*D^2+4*K₁*D*D₁‖ ≤ 3208*2^2+4*80*2*40 := by
      refine (norm_add_le ..).trans ?_
      simp only [norm_mul,norm_pow,show ‖(4:ℂ)‖ = 4 by norm_num]
      gcongr
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
    simp only [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ (2:ℝ)*2*((3208*2^2+4*80*2*40)+2*2*(40^2+2*3200)) := by gcongr
      _ ≤ _ := by norm_num
  · change ‖2*u*(p*(1/2-d)^2+n*(-1/2-d)^2)‖ ≤ 18
    have h1 : ‖1/2-d‖ ≤ 3/2 := (norm_sub_le ..).trans (by
      rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]; linarith only [hD'])
    have h2 : ‖-1/2-d‖ ≤ 3/2 := (norm_sub_le ..).trans (by
      rw [show ‖(-1/2:ℂ)‖ = 1/2 by norm_num]; linarith only [hD'])
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
    simp only [norm_mul,norm_pow]
    calc
      _ ≤ (2:ℝ)*2*(1*(3/2)^2+1*(3/2)^2) := by gcongr
      _ = _ := by norm_num

#print axioms appendixDisk_kernel_norm
end
end MathProofs.SequentialRobustLearning
