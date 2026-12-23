import MathProofs.SequentialUniformPosterior
import MathProofs.SequentialTiltedReferenceLimit
import MathProofs.SequentialRiskDerivativeAtZero

/-! The actual finite terminal risks converge to the Gaussian date risks
for weakly convergent compactly supported priors. This permits integration
over time without assuming convergence of the forecast on the tails. -/
open scoped Topology BigOperators NNReal
open Filter Set MeasureTheory ProbabilityTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def normalizedOracle (b z : ℝ) : ℝ := Real.tanh (b*z)/2

theorem continuous_tanh_real : Continuous Real.tanh := by
  rw [show Real.tanh = fun z ↦ Real.sinh z / Real.cosh z from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun z ↦ (Real.cosh_pos z).ne')

theorem normalizedOracle_abs_le (b z : ℝ) : |normalizedOracle b z| ≤ 1/2 := by
  have H := gaussianOracle_bounded b 1 z
  change |Real.tanh (b*z)/2| ≤ 1/2
  rw [abs_le]
  simpa only [gaussianOracle,Real.sqrt_one,mul_one,neg_div] using H

def referenceLoss (α β z d : ℝ) : ℝ :=
  Real.exp α * Real.cosh (β*z) * (normalizedOracle β z-d)^2

private theorem referenceLoss_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ referenceLoss p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold referenceLoss normalizedOracle
  have ht := continuous_tanh_real
  fun_prop

private theorem normalizedOracle_continuous (β : ℝ) :
    Continuous (fun z ↦ normalizedOracle β z) := by
  exact (continuous_tanh_real.comp' (f := fun z : ℝ ↦ β*z)
    (continuous_const.mul continuous_id)).div_const _

private theorem referenceLoss_factor_continuous (α β : ℝ) :
    Continuous (fun z ↦ Real.exp α * Real.cosh (β*z)) :=
  continuous_const.mul (Real.continuous_cosh.comp' (f := fun z : ℝ ↦ β*z)
    (continuous_const.mul continuous_id))

private theorem referenceLoss_continuous_fixed (α β : ℝ) {d : ℝ → ℝ} (hd : Continuous d) :
    Continuous (fun z ↦ referenceLoss α β z (d z)) :=
  (referenceLoss_factor_continuous α β).mul (((normalizedOracle_continuous β).sub hd).pow 2)

private theorem referenceLoss_measurable_fixed (α β : ℝ) {d : ℝ → ℝ} (hd : Measurable d) :
    Measurable (fun z ↦ referenceLoss α β z (d z)) :=
  (referenceLoss_factor_continuous α β).measurable.mul
    (((normalizedOracle_continuous β).measurable.sub hd).pow_const 2)

private theorem referenceLoss_bound {P B α β d : ℝ} (hP : α ≤ P) (hB : |β| ≤ B)
    (hd : |d| ≤ 1/2) (z : ℝ) : |referenceLoss α β z d| ≤ Real.exp P * Real.exp (B*|z|) := by
  have hp : 0 ≤ referenceLoss α β z d :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le) (sq_nonneg _)
  have hz : |β*z| ≤ B*|z| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hB (abs_nonneg _)
  have hC : Real.cosh (β*z) ≤ Real.exp (B*|z|) := by
    rw [Real.cosh_eq]
    have h1 := Real.exp_le_exp.mpr ((le_abs_self _).trans hz)
    have h2 := Real.exp_le_exp.mpr ((neg_le_abs _).trans hz)
    linarith
  have h := (abs_sub _ _).trans (add_le_add (normalizedOracle_abs_le β z) hd)
  have hsq : (normalizedOracle β z-d)^2 ≤ 1 := by
    have HH := pow_le_pow_left₀ (abs_nonneg _) (show |normalizedOracle β z-d| ≤ 1 by linarith) 2
    simpa [sq_abs] using HH
  rw [abs_of_nonneg hp,referenceLoss]
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans
    (by rw [mul_one]; exact mul_le_mul (Real.exp_le_exp.mpr hP) hC (Real.cosh_pos _).le (Real.exp_nonneg _))

private theorem eventually_real_upper {x : ℕ → ℝ} {x₀ : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) :
    ∀ᶠ n in atTop, x n ≤ |x₀|+1 := by
  filter_upwards [Metric.tendsto_nhds.mp hx 1 zero_lt_one] with n hn
  rw [Real.dist_eq] at hn
  linarith [(abs_lt.mp hn).2,le_abs_self x₀]

def safeCompactReport {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A)) (s z u : ℝ) : ℝ :=
  if |A*u| < 1 then compactKernelPosterior ν s z u else 0

private theorem safeCompactReport_abs_le {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A)) (s z u : ℝ) :
    |safeCompactReport ν s z u| ≤ 1/2 := by
  by_cases h : |A*u| < 1
  · simpa [safeCompactReport,h] using compactKernelPosterior_abs_le ν s z u h
  · norm_num [safeCompactReport,h]

private theorem safeCompactReport_measurable {A : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (s u : ℝ) :
    Measurable (fun z ↦ safeCompactReport ν s z u) := by
  by_cases h : |A*u| < 1
  · simpa [safeCompactReport,h] using compactKernelPosterior_measurable ν s u h
  · simp [safeCompactReport,h]

set_option maxHeartbeats 800000 in
theorem referenceRisk_integral_limit {A : ℝ} {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    {q u p b : ℕ → ℝ} {s α β : ℝ}
    (hs : Tendsto q atTop (𝓝 s)) (hu : Tendsto u atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 α)) (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun n ↦ ∫ z, referenceLoss (p n) (b n) z (safeCompactReport (μ n) (q n) z (u n)) ∂fairLaw (t n))
      atTop (𝓝 (∫ z, referenceLoss α β z (compactKernelPosterior ν s z 0) ∂gaussianReal 0 1)) := by
  let g (z : ℝ) := referenceLoss α β z (compactKernelPosterior ν s z 0)
  let F (n : ℕ) (z : ℝ) := referenceLoss (p n) (b n) z (safeCompactReport (μ n) (q n) z (u n))
  let P := |α|+1
  let B := |β|+1
  have hP : α ≤ P := by dsimp [P]; linarith [le_abs_self α]
  have hB : |β| ≤ B := by dsimp [B]; linarith
  have hg : Continuous g :=
    referenceLoss_continuous_fixed α β (compactKernelPosterior_gaussian_continuous ν s)
  have hF (n : ℕ) : Measurable (F n) :=
    referenceLoss_measurable_fixed (p n) (b n) (safeCompactReport_measurable (μ n) (q n) (u n))
  have hEnv : ∀ᶠ n in atTop, |A*u n| < 1 := by
    have H : Tendsto (fun n ↦ |A*u n|) atTop (𝓝 0) := by simpa using (hu.const_mul A).abs
    exact H.eventually (p := fun v ↦ v < 1) (gt_mem_nhds zero_lt_one)
  change Tendsto (fun n ↦ ∫ z, F n z ∂fairLaw (t n)) atTop (𝓝 (∫ z, g z ∂gaussianReal 0 1))
  refine fairLaw_integral_moving_expGrowth (N := t) (f := g) (F := F) ht hg hF
    (A := B) (C := Real.exp P) (by dsimp [B]; positivity) (Real.exp_nonneg _) ?_ ?_ ?_
  · intro z
    exact referenceLoss_bound hP hB (compactKernelPosterior_abs_le ν s z 0 (by simp)) z
  · filter_upwards [eventually_real_upper hp,eventually_real_upper hb.abs] with n hPn hBn z
    exact referenceLoss_bound hPn (by simpa only [abs_abs] using hBn)
      (safeCompactReport_abs_le (μ n) (q n) z (u n)) z
  · apply locallyUniform_of_moving_observation (F := F) (g := g) hg
    intro φ z z₀ hφ hz
    have hD := compactKernelPosterior_param_limit (hμ.comp hφ) (hs.comp hφ) hz (hu.comp hφ)
    have hD' : Tendsto (fun n ↦ safeCompactReport (μ (φ n)) (q (φ n)) (z n) (u (φ n))) atTop
        (𝓝 (compactKernelPosterior ν s z₀ 0)) := by
      refine hD.congr' ?_
      filter_upwards [hφ.eventually hEnv] with n hn
      simp [safeCompactReport,hn]
    have hK : Tendsto (fun n ↦ b (φ n)*z n) atTop (𝓝 (β*z₀)) := (hb.comp hφ).mul hz
    have hC := (Real.continuous_cosh.tendsto (β*z₀)).comp hK
    have hO := ((continuous_tanh_real.tendsto (β*z₀)).comp hK).div_const 2
    exact (((Real.continuous_exp.tendsto α).comp (hp.comp hφ)).mul hC).mul ((hO.sub hD').pow 2)

theorem phi_eq_gaussianPDFReal (z : ℝ) : phi z = gaussianPDFReal 0 1 z := by
  simp [phi,gaussianPDFReal_def,div_eq_mul_inv,mul_comm]

def gaussianDateRisk (a s : ℝ) (d : ℝ → ℝ) : ℝ :=
  ∫ z, gaussianMarginal a s z * (gaussianOracle a s z-d z)^2

theorem referenceLoss_integral_eq_gaussianDateRisk (a s : ℝ) (d : ℝ → ℝ) :
    (∫ z, referenceLoss (-(a^2*s)/2) (a*Real.sqrt s) z (d z) ∂gaussianReal 0 1) =
      gaussianDateRisk a s d := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0),gaussianDateRisk]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    dsimp only
    rw [← phi_eq_gaussianPDFReal]
    simp [referenceLoss,normalizedOracle,gaussianMarginal,gaussianOracle,smul_eq_mul,mul_assoc]

#print axioms referenceRisk_integral_limit
#print axioms referenceLoss_integral_eq_gaussianDateRisk
end
end MathProofs.SequentialRobustLearning
