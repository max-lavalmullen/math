import MathProofs.SequentialGaussianFactoredGap
import MathProofs.SequentialDyadicZeroShortTail

/-! The factored gap has a Gaussian tail with no large exponential factor. -/
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1100000

theorem factoredGap_kernel_tail_bound {b w u z : ℝ}
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1) (hw₀ : 10/21 ≤ w)
    (hu : u ∈ Icc 0 1) (hz : 6 ≤ z) :
    |realAppendixKernel 0 b b w u z - realAppendixKernel 0 0 b w u z| ≤ (3/2)*phi z := by
  let r := Real.exp (-(b*u*z))
  let ρ := (1-w)/w
  let k := ρ*Real.exp (b^2*u^2/2)
  have hρ : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
  have hρu : ρ ≤ 11/10 := (div_le_iff₀ hw.1).2 (by linarith only [hw₀])
  have hr : 0 ≤ r := Real.exp_nonneg _
  have hk : 0 ≤ k := mul_nonneg hρ (Real.exp_nonneg _)
  have huB := mul_le_mul hb.2 hu.2 hu.1 (by norm_num)
  have hBu : 0 ≤ b*u := mul_nonneg hb.1 hu.1
  have hE : b^2*u^2/2 - b*u*z ≤ 0 := by
    have h := mul_nonneg hBu (show 0 ≤ z-b*u/2 by linarith only [huB,hz])
    nlinarith only [h]
  have hKR : k*r ≤ ρ := by
    dsimp only [k,r]
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_of_le_one_right hρ (Real.exp_le_one_iff.mpr (by linarith only [hE]))
  have hN : 0 ≤ 2*ρ*k*r/(1+r^2) := by positivity
  have hU : 2*ρ*k*r/(1+r^2) ≤ 121/50 := by
    have hd : 1 ≤ 1+r^2 := le_add_of_nonneg_right (sq_nonneg _)
    calc
      _ ≤ 2*ρ*k*r := div_le_self (by positivity) hd
      _ = (2*ρ)*(k*r) := by ring
      _ ≤ (2*(11/10))*(11/10) :=
        mul_le_mul (by linarith only [hρu]) (hKR.trans hρu) (mul_nonneg hk hr) (by norm_num)
      _ = _ := by norm_num
  have hFactor : |2*ρ*k*r/(1+r^2)-1| ≤ (3/2:ℝ) :=
    abs_le.mpr ⟨by linarith only [hN],by linarith only [hU]⟩
  have h0 := zeroRiskKernel_nonneg_le_phi (b := b) (z := z) hu hw
  rw [realAppendixKernel_zero_ratio (b := b) (z := z) hu.1 hw] at h0
  change 0 ≤ u*phi z*(zeroRiskRatio r k)^2 ∧ _ at h0
  rw [gaussian_contactGap_kernel_factored (b := b) (z := z) hu.1 hw,abs_mul,abs_of_nonneg h0.1]
  exact (mul_le_mul h0.2 hFactor (abs_nonneg _) (phi_pos _).le).trans_eq (by ring)

theorem phi_at_gap_cutoff : phi 6 ≤ (3/8:ℝ)^18 := by
  have hs : 1 ≤ Real.sqrt (2*Real.pi) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  have h1 : (8:ℝ)/3 ≤ Real.exp 1 := (by norm_num : (8:ℝ)/3 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have h2 : (Real.exp 1)⁻¹ ≤ (3/8:ℝ) := by
    have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 8/3)).mpr h1
    convert h using 1 <;> norm_num
  have h3 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg 1)) h2 18
  unfold phi
  refine (div_le_self (Real.exp_nonneg _) hs).trans ?_
  rw [←Real.exp_neg,←Real.exp_nat_mul] at h3
  convert h3 using 2 <;> norm_num

theorem factoredGap_short_tail {b w u : ℝ}
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1) (hw₀ : 10/21 ≤ w) (hu : u ∈ Icc 0 1) :
    |∫ z in Ioi (6:ℝ), realAppendixKernel 0 b b w u z - realAppendixKernel 0 0 b w u z| <
      (6:ℝ)/10^9 := by
  let f := fun z ↦ realAppendixKernel 0 b b w u z - realAppendixKernel 0 0 b w u z
  have hI : IntegrableOn (fun z ↦ (3/2:ℝ)*phi z) (Ioi (6:ℝ)) :=
    (integrable_phi.const_mul (3/2)).integrableOn
  have hF : Continuous f := ((continuous_realAppendixKernel 0 b b w hw).comp
    (continuous_const.prodMk continuous_id)).sub ((continuous_realAppendixKernel 0 0 b w hw).comp
      (continuous_const.prodMk continuous_id))
  have hB : ∀ᵐ z ∂volume.restrict (Ioi (6:ℝ)), ‖f z‖ ≤ (3/2)*phi z := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
    simpa only [Real.norm_eq_abs] using factoredGap_kernel_tail_bound hb hw hw₀ hu hz.le
  have h := norm_integral_le_of_norm_le hI hB
  rw [Real.norm_eq_abs,integral_const_mul] at h
  calc
    _ ≤ (3/2:ℝ)*(∫ z in Ioi (6:ℝ), phi z) := h
    _ ≤ (3/2:ℝ)*(phi 6/6) := mul_le_mul_of_nonneg_left (integral_phi_tail_tangent (by norm_num)) (by norm_num)
    _ ≤ (3/2:ℝ)*((3/8:ℝ)^18/6) := by gcongr; exact phi_at_gap_cutoff
    _ < _ := by norm_num

#print axioms factoredGap_short_tail
end
end MathProofs.SequentialRobustLearning
