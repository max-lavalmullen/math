import MathProofs.WassersteinEntropyHeatBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The logarithmic blowup can be multiplied by the cutoff near its
zero set: the two bounds needed for the weighted Laplacian and
vanishing transition-band terms. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem cutoff_mul_abs_log {f : ℝ} (hf : 0 < f) (hf1 : f ≤ 1) :
    f * |Real.log f| ≤ 1 - f := by
  have Q := Real.one_sub_inv_le_log_of_pos hf
  have I := mul_le_mul_of_nonneg_left Q hf.le
  have h := Real.log_nonpos hf.le hf1
  rw [abs_of_nonpos h]
  have e : f * (1-f⁻¹) = f-1 := by rw [mul_sub,mul_one,mul_inv_cancel₀ hf.ne']
  rw [e] at I
  linarith

theorem cutoff_mul_abs_log_effective_time {ε f : ℝ} (hε : 0 < ε)
    (hf : 0 < f) (hf1 : f ≤ 1) :
    f*|Real.log (ε*f^2)| ≤ f*|Real.log ε| + 2*(1-f) := by
  rw [Real.log_mul hε.ne' (pow_ne_zero _ hf.ne'),Real.log_pow]
  have H := mul_le_mul_of_nonneg_left (abs_add_le (Real.log ε) ((2:ℝ)*Real.log f)) hf.le
  simp only [abs_mul,abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)] at H
  exact H.trans (by nlinarith [cutoff_mul_abs_log hf hf1])

theorem gaussian_entropy_cutoff_weight {q : ℕ} (μ : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] {R ε f : ℝ} (hR : 0 ≤ R) (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hf : 0 < f) (hf1 : f ≤ 1) :
    let s := Real.toNNReal (ε*f^2)
    let B := ∫ z, (∫ y, gaussianHeatDensity s (y,z) ∂μ) *
      Real.log (∫ y, gaussianHeatDensity s (y,z) ∂μ)
    f*|B| ≤ f*(|Real.log (heatNormalizingConstant q 1)|+R/2+(q:ℝ)) +
      (q:ℝ)/2*(f*|Real.log ε|+2*(1-f)) := by
  intro s B
  have hp : 0 < ε*f^2 := by positivity
  have hS : 0 < s := Real.toNNReal_pos.mpr hp
  have hff : f^2 ≤ 1 := by nlinarith [sq_nonneg (1-f),mul_le_mul_of_nonneg_left hf1 hf.le]
  have e : (s:ℝ) = ε*f^2 := Real.coe_toNNReal _ hp.le
  have hs1 : (s:ℝ) ≤ 1 := by rw [e]; exact (mul_le_of_le_one_right hε.le hff).trans hε1
  have H := gaussian_entropy_endpoint_log_bound hS.ne' hs1 μ hR hu
  change |B| ≤ _ at H
  rw [e] at H
  calc
    _ ≤ f*(|Real.log (heatNormalizingConstant q 1)|+R/2+(q:ℝ)+(q:ℝ)/2*|Real.log (ε*f^2)|) :=
      mul_le_mul_of_nonneg_left H hf.le
    _ ≤ _ := by
      have L := mul_le_mul_of_nonneg_left (cutoff_mul_abs_log_effective_time hε hf hf1)
        (show 0 ≤ (q:ℝ)/2 by positivity)
      linarith

theorem cutoff_band_log_vanishes {ε : ℝ}  :
    Tendsto (fun δ : ℝ ↦ δ * (1+|Real.log ε|+2*|Real.log δ|))
      (𝓝[>] 0) (𝓝 0) := by
  have L : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [zero_mul] using
      (Real.continuous_mul_log.continuousAt (x:=0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have A : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have H := ((A.mul (tendsto_const_nhds (x:=1+|Real.log ε|))).sub
    ((tendsto_const_nhds (x:=(2:ℝ))).mul L))
  simp only [zero_mul,mul_zero,sub_zero] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Iio_mem_nhds (show (0:ℝ) < 1 by norm_num) |> mem_nhdsWithin_of_mem_nhds] with x x0 x1
  have ht : 0 ≤ x := (show 0 < x from x0).le
  have hx : x ≤ 1 := (show x < 1 from x1).le
  rw [abs_of_nonpos (Real.log_nonpos ht hx)]
  ring

#print axioms gaussian_entropy_cutoff_weight
#print axioms cutoff_band_log_vanishes
end
end WassersteinHarmonicMapUniqueness
