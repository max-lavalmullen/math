import MathProofs.WassersteinGaussianSourceTail
import MathProofs.WassersteinGaussianConvolutionHessian

/-! Uniform actual Gaussian and time-jet bounds on a compact interval
of positive heat times; compact latent support, arbitrary target. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianRealHeatTimeJet {q : ℕ} (t : ℝ) (y z : HeatCoord q) : ℝ :=
  gaussianRealHeatKernel t y z * gaussianKernelTimeFactor t y z

theorem gaussianRealHeatTimeJet_left_measurable {q : ℕ} (t : ℝ) (z : HeatCoord q) :
    Measurable (fun y ↦ gaussianRealHeatTimeJet t y z) :=
  (gaussianRealHeatKernel_measurable_left t z).mul
    (measurable_const.add ((Finset.measurable_sum _ fun j _ ↦
      (measurable_const.sub (measurable_pi_apply j)).pow_const 2).div_const _))

theorem gaussianRealHeatTimeJet_right_measurable {q : ℕ} (t : ℝ) :
    Measurable (fun p : HeatCoord q × HeatCoord q ↦ gaussianRealHeatTimeJet t p.1 p.2) := by
  let S : HeatCoord q × HeatCoord q → ℝ := fun p ↦ ∑ j,(p.2 j-p.1 j)^2
  have mS : Measurable S :=
    Finset.measurable_sum _ fun j _ ↦ (((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply j).comp measurable_fst)).pow_const 2
  change Measurable (fun p : HeatCoord q × HeatCoord q ↦
    (heatNormalizingConstant q t * Real.exp (-S p/(4*t)))*(-(q:ℝ)/(2*t)+S p/(4*t^2)))
  exact (((mS.neg.div_const _).exp.const_mul _).mul (measurable_const.add (mS.div_const _)))

theorem gaussianRealHeat_pair_measurable {q : ℕ} (t : ℝ) :
    Measurable (fun p : HeatCoord q × HeatCoord q ↦ gaussianRealHeatKernel t p.1 p.2) := by
  unfold gaussianRealHeatKernel
  exact ((Finset.measurable_sum _ fun j _ ↦ (((measurable_pi_apply j).comp measurable_snd).sub
    ((measurable_pi_apply j).comp measurable_fst)).pow_const 2).neg.div_const _).exp.const_mul _

theorem gaussianRealHeat_time_uniform_envelope {q : ℕ} {a b R : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R) :
    ∃ P : HeatCoord q → ℝ, Integrable P volume ∧ (∀ z, 0 ≤ P z) ∧
      ∀ {t : ℝ}, a ≤ t → t ≤ b → ∀ y z : HeatCoord q, heatNormSq y ≤ R →
        |gaussianRealHeatKernel t y z| ≤ P z ∧ |gaussianRealHeatTimeJet t y z| ≤ P z := by
  let C := heatNormalizingConstant q a*Real.exp (R/(4*b))
  let D := (q:ℝ)/(2*a)+(1+R)/(2*a^2)
  let c := 1/(8*b)
  let P (z : HeatCoord q) := (C*(1+D))*((1+heatNormSq z)^1*Real.exp (-c*heatNormSq z))
  have hb : 0 < b := ha.trans_le hab
  have c0 : 0 < c := by dsimp [c]; positivity
  have C0 : 0 ≤ C := by dsimp [C,heatNormalizingConstant]; positivity
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨P,(gaussian_polynomial_integrable c0 1).const_mul _,fun z ↦ ?_,?_⟩
  · have hz : 0 ≤ heatNormSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp [P]; positivity
  intro t hta htb y z hy
  have t0 : 0 < t := ha.trans_le hta
  let ss := Real.toNNReal t
  have E : (ss:ℝ) = t := Real.coe_toNNReal _ t0.le
  have Hz : 0 ≤ heatNormSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have G0 : 0 ≤ gaussianRealHeatKernel t y z := by unfold gaussianRealHeatKernel heatNormalizingConstant; positivity
  have GB : gaussianRealHeatKernel t y z ≤ C*Real.exp (-c*heatNormSq z) := by
    have J := (gaussian_heat_uniform_tail_pointwise ha (show a ≤ (ss:ℝ) by rwa [E])
      (show (ss:ℝ) ≤ b by rwa [E]) y z hy).2
    have F : -(heatNormSq z/2-R)/(4*b) = R/(4*b)+(-c*heatNormSq z) := by dsimp [c]; ring
    rw [F,Real.exp_add,← mul_assoc,← gaussianRealHeatKernel_agrees,E] at J
    exact J
  have GB' : |gaussianRealHeatKernel t y z| ≤ C*Real.exp (-c*heatNormSq z) := by rwa [abs_of_nonneg G0]
  have DH : |gaussianKernelTimeFactor t y z| ≤ D*(1+heatNormSq z) := by
    have F := gaussian_source_coefficient_polynomial (a:=a) (t:=t) (T:=1) (c:=1)
      ha hta hR zero_le_one (by norm_num) y z (0:HeatCoord q) hy
    simpa [D,gaussianKernelLatentFactor] using F
  have a1 : 1 ≤ (1+D)*(1+heatNormSq z) := by nlinarith [mul_nonneg D0 Hz]
  have A := mul_le_mul_of_nonneg_right a1 (show 0 ≤ C*Real.exp (-c*heatNormSq z) from by positivity)
  constructor
  · refine GB'.trans ?_
    dsimp only [P]; rw [pow_one]
    simpa only [one_mul,show ((1+D)*(1+heatNormSq z))*(C*Real.exp (-c*heatNormSq z)) =
      (C*(1+D))*((1+heatNormSq z)*Real.exp (-c*heatNormSq z)) by ring] using A
  · rw [gaussianRealHeatTimeJet,abs_mul]
    refine (mul_le_mul GB' DH (abs_nonneg _) (by positivity)).trans ?_
    have H := mul_le_mul_of_nonneg_right (show D ≤ 1+D by linarith)
      (show 0 ≤ C*((1+heatNormSq z)*Real.exp (-c*heatNormSq z)) from by positivity)
    convert H using 1 <;> dsimp [P] <;> ring

#print axioms gaussianRealHeat_time_uniform_envelope
end
end WassersteinHarmonicMapUniqueness
