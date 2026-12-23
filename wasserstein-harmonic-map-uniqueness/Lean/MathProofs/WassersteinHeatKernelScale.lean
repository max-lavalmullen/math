import MathProofs.WassersteinHeatTestMoment
import MathProofs.WassersteinLatentHeatKernel
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Identification of the transported kernel with the actual Gaussian
covariance, including zero time (no artificial singular density). -/
open MeasureTheory ProbabilityTheory ContinuousLinearMap Set Filter
open scoped ContDiff NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d q : ℕ}
def amplitudeHeatTime (t : ℝ) : ℝ≥0 := ⟨t^2,sq_nonneg _⟩

theorem latentHeatKernel_apply_positive {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {b : Coord d → ℝ} (hb : Measurable b) (x : Coord d) (hx : 0 < b x) :
    latentHeatKernel b κ (heatNoise q 1) x =
      ((κ x).prod (heatNoise q (amplitudeHeatTime (b x)))).map
        (fun p : Coord q × Coord q ↦ p.1+p.2) := by
  let s := amplitudeHeatTime (b x)
  have hs : s ≠ 0 := by
    intro e
    have h := congrArg (fun t : ℝ≥0 ↦ (t : ℝ)) e
    exact (sq_pos_of_ne_zero hx.ne').ne' h
  have hScale : (heatNoise q 1).map (fun n : Coord q ↦ b x • n) = heatNoise q s := by
    have H := heatNoise_scale (q := q) hs
    change (heatNoise q 1).map (fun n : Coord q ↦ Real.sqrt ((b x)^2) • n) = heatNoise q s at H
    rwa [Real.sqrt_sq hx.le] at H
  letI := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  have sc : Measurable (fun n : Coord q ↦ b x • n) := measurable_const.smul measurable_id
  have M := Measure.map_prod_map (κ x) (heatNoise q 1) (f := id) measurable_id sc
  rw [Measure.map_id] at M
  rw [latentHeatKernel_apply hb, ← hScale, M,
    Measure.map_map (measurable_fst.add measurable_snd) (measurable_id.prodMap sc)]
  rfl

theorem latentHeatDrift_positive {b : Coord d → ℝ} (hb : Differentiable ℝ b)
    (x e : Coord d) (n : Coord q) (j : Fin q) (hx : b x ≠ 0) :
    (fderiv ℝ b x e) * n j =
      (fderiv ℝ (fun z ↦ (b z)^2) x e) * (b x * n j) / (2 * (b x)^2) := by
  have D := ((hb x).hasFDerivAt.pow 2).fderiv
  rw [D]
  simp only [smul_apply, smul_eq_mul, Nat.cast_ofNat, pow_one]
  field_simp
  ring

theorem latentHeatDrift_zero {b : Coord d → ℝ} (hb : ∀ x, 0 ≤ b x)
    {x : Coord d} (hx : b x = 0) : fderiv ℝ b x = 0 := by
  have h : IsLocalMin b x := Eventually.of_forall (fun y ↦ hx ▸ hb y)
  exact h.fderiv_eq_zero

#print axioms latentHeatKernel_apply_positive
#print axioms latentHeatDrift_zero
end
end WassersteinHarmonicMapUniqueness
