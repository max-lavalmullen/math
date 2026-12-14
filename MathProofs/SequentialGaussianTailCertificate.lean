import MathProofs.SequentialGaussianHalfLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Complex.ExponentialBounds

/-! A rationally checked bound for the omitted observation tail z ≥ 14.
The proof uses a linear exponential envelope rather than an asymptotic
Mills approximation and retains the manuscript's 2e-12 cutoff slack. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem appendix_tail_envelope_pointwise {t : ℝ} (ht : (17:ℝ)/2 ≤ t) :
    (40:ℝ)*(t+11)^2*phi t ≤
      (40:ℝ)*(39/2)^2*phi (17/2)*Real.exp (-(13/2)*(t-17/2)) := by
  let x := t-17/2
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  have hP : t+11 ≤ (39/2)*Real.exp x := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by norm_num : 0 ≤ (39:ℝ)/2)
    dsimp [x] at h hx
    linarith only [h,hx]
  have hS := pow_le_pow_left₀ (show 0 ≤ t+11 by linarith) hP 2
  have hφ : phi t ≤ phi (17/2)*Real.exp (-(17/2)*x) := by
    unfold phi
    rw [div_mul_eq_mul_div,←Real.exp_add]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    dsimp [x]
    nlinarith only [sq_nonneg (t-17/2)]
  calc
    _ ≤ 40*((39/2)*Real.exp x)^2*(phi (17/2)*Real.exp (-(17/2)*x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hφ (phi_pos _).le (by positivity)
    _ = _ := by
      rw [mul_pow,←Real.exp_nat_mul]
      have h : (2:ℝ)*x + (-(17/2))*x = -(13/2)*x := by ring
      calc
        _ = 40*(39/2)^2*phi (17/2)*(Real.exp (2*x)*Real.exp (-(17/2)*x)) := by norm_num; ring
        _ = _ := by rw [←Real.exp_add,h]

theorem appendix_phi_at_cutoff_bound : phi (17/2) ≤ (3/8:ℝ)^36 := by
  have hs : 1 ≤ Real.sqrt (2*Real.pi) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  have h0 : Real.exp (-((17/2:ℝ)^2)/2) ≤ Real.exp (-36) := Real.exp_le_exp.mpr (by norm_num)
  have h1 : (8:ℝ)/3 ≤ Real.exp 1 := (by norm_num : (8:ℝ)/3 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have h2 : (Real.exp 1)⁻¹ ≤ (3/8:ℝ) := by
    have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 8/3)).mpr h1
    convert h using 1 <;> norm_num
  have h3 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg 1)) h2 36
  unfold phi
  refine (div_le_self (Real.exp_nonneg _) hs).trans (h0.trans ?_)
  rw [←Real.exp_neg,←Real.exp_nat_mul] at h3
  convert h3 using 2 <;> norm_num

theorem appendix_tail_envelope_integral :
    (∫ t in Ioi ((17:ℝ)/2), 40*(t+11)^2*phi t) < (2:ℝ)/10^12 := by
  let d : ℝ := 17/2
  let r : ℝ := -(13/2)
  let C : ℝ := 40*(39/2)^2*phi d
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (phi_pos _).le
  have hr : r < 0 := by norm_num [r]
  have hE : IntegrableOn (fun t : ℝ ↦ C*Real.exp (r*(t-d))) (Ioi d) := by
    have H := (integrableOn_exp_mul_Ioi hr d).const_mul (C*Real.exp (-r*d))
    refine H.congr (Eventually.of_forall fun t ↦ ?_)
    change C*Real.exp (-r*d)*Real.exp (r*t) = C*Real.exp (r*(t-d))
    rw [show r*(t-d) = -r*d+r*t by ring,Real.exp_add]
    ring
  have hX (t : ℝ) (ht : t ∈ Ioi d) : 40*(t+11)^2*phi t ≤ C*Real.exp (r*(t-d)) :=
    appendix_tail_envelope_pointwise (le_of_lt ht)
  have hI : IntegrableOn (fun t : ℝ ↦ 40*(t+11)^2*phi t) (Ioi d) := by
    have hc : Continuous (fun t : ℝ ↦ 40*(t+11)^2*phi t) := by
      have hp : Continuous phi := by unfold phi; fun_prop
      fun_prop
    refine hE.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (phi_pos _).le)]
    exact hX t ht
  have hEval : (∫ t in Ioi d, C*Real.exp (r*(t-d))) = C/(-r) := by
    have H : (fun t : ℝ ↦ C*Real.exp (r*(t-d))) =
        (fun t ↦ (C*Real.exp (-r*d))*Real.exp (r*t)) := by
      funext t
      rw [show r*(t-d) = -r*d+r*t by ring,Real.exp_add]
      ring
    rw [H,integral_const_mul,integral_exp_mul_Ioi hr d]
    rw [show -r*d = -(r*d) by ring,Real.exp_neg]
    field_simp [(Real.exp_pos (r*d)).ne',hr.ne']
    ring
  calc
    _ ≤ (∫ t in Ioi d, C*Real.exp (r*(t-d))) := setIntegral_mono_on hI hE measurableSet_Ioi hX
    _ = C/(-r) := hEval
    _ ≤ (40:ℝ)*(39/2)^2*(3/8)^36/(13/2) := by
      dsimp [C,d,r]
      rw [neg_neg]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left appendix_phi_at_cutoff_bound
        (by norm_num)) (by norm_num)
    _ < _ := by norm_num

#print axioms appendix_tail_envelope_integral
end
end MathProofs.SequentialRobustLearning
