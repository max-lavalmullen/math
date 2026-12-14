import MathProofs.SequentialDyadicZeroRisk
import Mathlib.Data.Complex.ExponentialBounds

/-! A much earlier observation cutoff suffices at zero trial strength. -/
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 900000

theorem phi_gaussian_tangent (c z : ℝ) : phi z ≤ phi c * Real.exp (-c*(z-c)) := by
  unfold phi
  rw [div_mul_eq_mul_div,←Real.exp_add]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith only [sq_nonneg (z-c)]

theorem integral_phi_tail_tangent {c : ℝ} (hc : 0 < c) :
    (∫ z in Ioi c, phi z) ≤ phi c/c := by
  let C := phi c * Real.exp (c*c)
  let f := fun z : ℝ ↦ C * Real.exp (-c*z)
  have hC : IntegrableOn f (Ioi c) := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) c).const_mul _
  have hF : ∀ z, phi c * Real.exp (-c*(z-c)) = f z := by
    intro z
    dsimp [f,C]
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring
  have hI : (∫ z in Ioi c, f z) = phi c/c := by
    unfold f C
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hc) c]
    rw [show -c*c = -(c*c) by ring,Real.exp_neg]
    calc
      _ = (phi c/c)*(Real.exp (c*c)*(Real.exp (c*c))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one]
  calc
    _ ≤ (∫ z in Ioi c, f z) := by
      apply setIntegral_mono_on integrable_phi.integrableOn hC measurableSet_Ioi
      intro z _
      rw [←hF]
      exact phi_gaussian_tangent c z
    _ = _ := hI

theorem phi_at_zero_short_cutoff : phi (11/2) ≤ (3/8:ℝ)^15 := by
  have hs : 1 ≤ Real.sqrt (2*Real.pi) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  have h0 : Real.exp (-((11/2:ℝ)^2)/2) ≤ Real.exp (-15) := Real.exp_le_exp.mpr (by norm_num)
  have h1 : (8:ℝ)/3 ≤ Real.exp 1 := (by norm_num : (8:ℝ)/3 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have h2 : (Real.exp 1)⁻¹ ≤ (3/8:ℝ) := by
    have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 8/3)).mpr h1
    convert h using 1 <;> norm_num
  have h3 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg 1)) h2 15
  unfold phi
  refine (div_le_self (Real.exp_nonneg _) hs).trans (h0.trans ?_)
  rw [←Real.exp_neg,←Real.exp_nat_mul] at h3
  convert h3 using 2 <;> norm_num

theorem zeroRiskKernel_nonneg_le_phi {b w u z : ℝ} (hu : u ∈ Icc 0 1) (hw : w ∈ Ioo 0 1) :
    0 ≤ realAppendixKernel 0 0 b w u z ∧ realAppendixKernel 0 0 b w u z ≤ phi z := by
  let d := saddleForecast b w (u^2) z
  have hd := saddleForecast_bounded b w (u^2) z hw
  have hD : (2*d)^2 ≤ 1 := by
    have hA : |2*d| ≤ 1 := abs_le.mpr ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hA 2
  rw [realAppendixKernel_zero_ratio hu.1 hw,←saddleForecast_eq_exp_ratio b w u z hu.1 hw]
  change 0 ≤ u*phi z*(2*d)^2 ∧ u*phi z*(2*d)^2 ≤ phi z
  exact ⟨mul_nonneg (mul_nonneg hu.1 (phi_pos _).le) (sq_nonneg _),
    (mul_le_mul_of_nonneg_left hD (mul_nonneg hu.1 (phi_pos _).le)).trans
      (by simpa using mul_le_mul_of_nonneg_right hu.2 (phi_pos _).le)⟩

theorem zeroRiskKernel_short_tail {b w u : ℝ} (hu : u ∈ Icc 0 1) (hw : w ∈ Ioo 0 1) :
    |∫ z in Ioi (11/2:ℝ), realAppendixKernel 0 0 b w u z| < (8:ℝ)/10^8 := by
  let f := fun z ↦ realAppendixKernel 0 0 b w u z
  have hM : Continuous f :=
    (continuous_realAppendixKernel 0 0 b w hw).comp (continuous_const.prodMk continuous_id)
  have hI : IntegrableOn f (Ioi (11/2:ℝ)) := by
    apply integrable_phi.integrableOn.mono' hM.aestronglyMeasurable
    exact Eventually.of_forall (fun z ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (zeroRiskKernel_nonneg_le_phi (z := z) hu hw).1]
      exact (zeroRiskKernel_nonneg_le_phi (z := z) hu hw).2)
  have hN : 0 ≤ ∫ z in Ioi (11/2:ℝ), f z :=
    integral_nonneg (fun z ↦ (zeroRiskKernel_nonneg_le_phi (z := z) hu hw).1)
  change |∫ z in Ioi (11/2:ℝ), f z| < _
  rw [abs_of_nonneg hN]
  calc
    _ ≤ ∫ z in Ioi (11/2:ℝ), phi z :=
      setIntegral_mono_on hI integrable_phi.integrableOn measurableSet_Ioi
        (fun z _ ↦ (zeroRiskKernel_nonneg_le_phi (z := z) hu hw).2)
    _ ≤ phi (11/2)/(11/2) := integral_phi_tail_tangent (by norm_num)
    _ ≤ (3/8:ℝ)^15/(11/2) :=
      div_le_div_of_nonneg_right phi_at_zero_short_cutoff (by norm_num)
    _ < _ := by norm_num

#print axioms zeroRiskKernel_short_tail
end
end MathProofs.SequentialRobustLearning
