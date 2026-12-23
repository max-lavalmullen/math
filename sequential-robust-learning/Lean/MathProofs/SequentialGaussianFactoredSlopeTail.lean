import MathProofs.SequentialGaussianFactoredSlopeBound
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1300000

private theorem tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have hop : Tendsto (fun x : ℝ ↦ -(x^2)/2) atTop atBot := by
    have h := (tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg
      (show -(1:ℝ)/2 < 0 by norm_num)
    exact h.congr' (Eventually.of_forall (fun _ ↦ by ring))
  unfold phi
  simpa only [zero_div] using (Real.tendsto_exp_atBot.comp hop).div_const (Real.sqrt (2*Real.pi))

private theorem integral_firstMoment_phi_tail (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (fun z ↦ z*phi z) (Ioi c) ∧ (∫ z in Ioi c, z*phi z) = phi c := by
  have hD (z : ℝ) (_ : z ∈ Ici c) : HasDerivAt (fun x ↦ -phi x) (z*phi z) z := by
    convert (hasDerivAt_phi z).neg using 1
    ring
  have hp (z : ℝ) (hz : z ∈ Ioi c) : 0 ≤ z*phi z :=
    mul_nonneg (hc.trans hz.le) (phi_pos z).le
  have ht : Tendsto (fun z ↦ -phi z) atTop (𝓝 0) := by
    simpa using tendsto_phi_atTop.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hD hp ht,?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hD hp ht

private theorem phi_at_slope_cutoff : phi 6 ≤ (3/8:ℝ)^18/2 := by
  have hs : 2 ≤ Real.sqrt (2*Real.pi) := by
    convert Real.sqrt_le_sqrt (show (4:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three]) using 1
    norm_num
  have h1 : (8:ℝ)/3 ≤ Real.exp 1 := (by norm_num : (8:ℝ)/3 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have h2 : (Real.exp 1)⁻¹ ≤ (3/8:ℝ) := by
    have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 8/3)).mpr h1
    convert h using 1 <;> norm_num
  have h3 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg 1)) h2 18
  have h4 : Real.exp (-18) ≤ (3/8:ℝ)^18 := by
    rw [← Real.exp_neg,← Real.exp_nat_mul] at h3
    convert h3 using 2 <;> norm_num
  unfold phi
  rw [show -((6:ℝ)^2)/2 = -18 by norm_num]
  exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) hs).trans
    (div_le_div_of_nonneg_right h4 (by norm_num))

theorem factoredSlope_short_tail {b w u : ℝ}
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1) (hw₀ : 10/21 ≤ w) (hu : u ∈ Icc 0 1) :
    |∫ z in Ioi (6:ℝ), realAppendixKernel 1 b b w u z| < (6:ℝ)/10^8 := by
  let f := fun z ↦ realAppendixKernel 1 b b w u z
  obtain ⟨hm,hM⟩ := integral_firstMoment_phi_tail 6 (by norm_num)
  have hp : IntegrableOn phi (Ioi (6:ℝ)) := integrable_phi.integrableOn
  have hI : IntegrableOn (fun z ↦ 4*(z*phi z)+3*phi z) (Ioi (6:ℝ)) :=
    (hm.const_mul 4).add (hp.const_mul 3)
  have hB : ∀ᵐ z ∂volume.restrict (Ioi (6:ℝ)), ‖f z‖ ≤ 4*(z*phi z)+3*phi z := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs]
    exact (factoredSlope_kernel_tail_bound hb hw hw₀ hu
      ((by norm_num : (0:ℝ) ≤ 6).trans hz.le)).trans_eq (by ring)
  have hh := norm_integral_le_of_norm_le hI hB
  rw [Real.norm_eq_abs,integral_add (hm.const_mul 4) (hp.const_mul 3),
      integral_const_mul,integral_const_mul,hM] at hh
  calc
    _ ≤ 4*phi 6+3*(∫ z in Ioi (6:ℝ), phi z) := hh
    _ ≤ 4*phi 6+3*(phi 6/6) := by gcongr; exact integral_phi_tail_tangent (by norm_num)
    _ = (9/2)*phi 6 := by ring
    _ ≤ (9/2)*((3/8:ℝ)^18/2) := mul_le_mul_of_nonneg_left phi_at_slope_cutoff (by norm_num)
    _ < _ := by norm_num

#print axioms factoredSlope_short_tail
end
end MathProofs.SequentialRobustLearning

