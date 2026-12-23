import MathProofs.SequentialRobustLearning
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Exact two-state Gaussian densities, posterior mean, and Pythagorean
identity. These model the actual oracle and the Appendix state-error test. -/
open scoped Topology
open Set Filter MeasureTheory ProbabilityTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem phi_eq_unitPDF (z : ℝ) : phi z = gaussianPDFReal 0 1 z := by
  simp [phi,gaussianPDFReal_def,div_eq_mul_inv,mul_comm]

theorem phi_even (z : ℝ) : phi (-z) = phi z := by
  simp [phi]

theorem saddleForecast_odd (b w s z : ℝ) :
    saddleForecast b w s (-z) = -saddleForecast b w s z := by
  simp [saddleForecast,mul_neg,neg_div]

theorem saddleForecast_bounded (b w s z : ℝ) (hw : w ∈ Ioo 0 1) :
    saddleForecast b w s z ∈ Icc (-(1:ℝ)/2) (1/2) := by
  let k := b*Real.sqrt s*z
  let e := (1-w)/w*Real.exp (b^2*s/2)
  have he : 0 ≤ e := mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  have hd : 0 < 2*(Real.cosh k+e) := by linarith [Real.cosh_pos k]
  have hp := Real.sinh_lt_cosh k
  have hn : -Real.sinh k < Real.cosh k := by simpa using Real.sinh_lt_cosh (-k)
  change -(1:ℝ)/2 ≤ Real.sinh k / (2*(Real.cosh k+e)) ∧
    Real.sinh k / (2*(Real.cosh k+e)) ≤ 1/2
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith

theorem continuous_saddleForecast (b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ saddleForecast b w p.1 p.2) := by
  unfold saddleForecast
  refine Continuous.div (by fun_prop) (by fun_prop) (fun p ↦ ?_)
  have he : 0 ≤ (1-w)/w*Real.exp (b^2*p.1/2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  linarith [Real.cosh_pos (b*Real.sqrt p.1*p.2)]

theorem gauss_shift_factor (u z : ℝ) :
    phi (z-u) = (phi z * Real.exp (-(u^2)/2)) * Real.exp (u*z) := by
  unfold phi
  rw [show Real.exp (-(z^2)/2) / Real.sqrt (2*Real.pi) * Real.exp (-(u^2)/2) * Real.exp (u*z)
    = (Real.exp (-(z^2)/2) * Real.exp (-(u^2)/2) * Real.exp (u*z)) / Real.sqrt (2*Real.pi) by ring,
    ←Real.exp_add,←Real.exp_add]
  congr 2
  ring

theorem gaussian_joint_oracle (a s z : ℝ) (hs : 0 ≤ s) :
    let u := a*Real.sqrt s
    let fp := phi (z-u)
    let fm := phi (z+u)
    gaussianMarginal a s z = (fp+fm)/2 ∧
    gaussianOracle a s z = weightedMean fp fm (1/2) (-(1:ℝ)/2) := by
  dsimp only
  set u := a*Real.sqrt s with hu
  have hU : u^2 = a^2*s := by rw [hu,mul_pow,Real.sq_sqrt hs]
  have hm : phi (z+u) = (phi z*Real.exp (-(u^2)/2))*Real.exp (-(u*z)) := by
    simpa only [sub_neg_eq_add,neg_sq,neg_mul] using gauss_shift_factor (-u) z
  rw [gauss_shift_factor u z,hm]
  constructor
  · unfold gaussianMarginal
    rw [←hU,←hu,Real.cosh_eq]
    ring
  · unfold gaussianOracle weightedMean
    rw [←hu,Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
    have hG : 0 < phi z * Real.exp (-(u^2)/2) := mul_pos (phi_pos _) (Real.exp_pos _)
    have hE : 0 < Real.exp (u*z)+Real.exp (-(u*z)) := by positivity
    field_simp [hG.ne',hE.ne',show
      phi z * Real.exp (-(u^2)/2) * Real.exp (u*z) +
      phi z * Real.exp (-(u^2)/2) * Real.exp (-(u*z)) ≠ 0 by positivity]
    <;> ring

theorem gaussian_oracle_risk_le_state_pointwise (a s z d : ℝ) (hs : 0 ≤ s) :
    gaussianMarginal a s z * (gaussianOracle a s z-d)^2 ≤
      (phi (z-a*Real.sqrt s)*(1/2-d)^2 + phi (z+a*Real.sqrt s)*(-(1:ℝ)/2-d)^2)/2 := by
  obtain ⟨hm,ho⟩ := gaussian_joint_oracle a s z hs
  let fp := phi (z-a*Real.sqrt s)
  let fm := phi (z+a*Real.sqrt s)
  have h := weighted_square_decomposition fp fm (1/2) (-(1:ℝ)/2) d
    (add_pos (phi_pos _) (phi_pos _)).ne'
  change gaussianMarginal a s z * (gaussianOracle a s z-d)^2 ≤
    (fp*(1/2-d)^2+fm*(-(1:ℝ)/2-d)^2)/2
  rw [hm,ho]
  change (fp+fm)/2*(weightedMean fp fm (1/2) (-(1:ℝ)/2)-d)^2 ≤ _
  have hp : 0 < fp := phi_pos _
  have hn : 0 < fm := phi_pos _
  have h0 : 0 ≤ fp * fm / (fp+fm) * ((1:ℝ)/2 - (-(1:ℝ)/2))^2 := by positivity
  rw [h]
  linarith only [h0]

#print axioms gaussian_joint_oracle
#print axioms gaussian_oracle_risk_le_state_pointwise
end
end MathProofs.SequentialRobustLearning
