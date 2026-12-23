import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Data.Real.Pi.Bounds

/-!
# Sequential robust learning — internal formalization checkpoint

The Gaussian and finite-count definitions below correspond to equations (1)–(3)
of *Two Least-Favorable Signal Strengths in Sequential Robust Learning*.
The proved lemmas cover squared-loss projection, the contact-point step of
the saddle argument, and the finite terminal-date illustration. This file
does NOT yet prove the paper's main result; its statement is held separately
as an explicit verification target rather than postulated.
-/

open scoped BigOperators Topology
open MeasureTheory Set Filter

noncomputable section
namespace MathProofs.SequentialRobustLearning

/-- Density of a standard real Gaussian. -/
def phi (z : ℝ) : ℝ := Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-- The marginal density of the normalized observation, conditional on `a,s`. -/
def gaussianMarginal (a s z : ℝ) : ℝ :=
  phi z * Real.exp (-(a ^ 2 * s) / 2) * Real.cosh (a * Real.sqrt s * z)

/-- Oracle forecast after subtracting one half. -/
def gaussianOracle (a s z : ℝ) : ℝ :=
  Real.tanh (a * Real.sqrt s * z) / 2

abbrev Forecast := ℝ → ℝ → ℝ

/-- Joint time/observation risk (no claim of independence across dates). -/
def gaussianRisk (a : ℝ) (d : Forecast) : ℝ :=
  ∫ s in (0:ℝ)..1, ∫ z, gaussianMarginal a s z * (gaussianOracle a s z - d s z) ^ 2

/-- Mixture forecast for a prior on the nonnegative strength coordinate. -/
def gaussianBayes (μ : Measure ℝ) (s z : ℝ) : ℝ :=
  (∫ a, gaussianMarginal a s z * gaussianOracle a s z ∂μ) /
  (∫ a, gaussianMarginal a s z ∂μ)

def gaussianBayesValue (μ : Measure ℝ) : ℝ :=
  ∫ a, gaussianRisk a (gaussianBayes μ) ∂μ

def Prior (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0

def ForecastAdmissible (d : Forecast) : Prop :=
  Measurable (Function.uncurry d) ∧ ∀ s z, d s z ∈ Set.Icc (-(1:ℝ)/2) (1/2)

/-- Binomial count likelihood conditional on the indicated state. -/
def countLikelihood (x : ℝ) (t k : ℕ) (positiveState : Bool) : ℝ :=
  let p := if positiveState then (1+x)/2 else (1-x)/2
  (t.choose k : ℝ) * p ^ k * (1-p) ^ (t-k)

def countProbability (x : ℝ) (t k : ℕ) : ℝ :=
  (countLikelihood x t k true + countLikelihood x t k false) / 2

/-- The formula takes value zero on impossible counts without changing risk. -/
def countOracle (x : ℝ) (t k : ℕ) : ℝ :=
  (countLikelihood x t k true - countLikelihood x t k false) /
  (2 * (countLikelihood x t k true + countLikelihood x t k false))

def finiteRisk (T : ℕ) (x : ℝ) (d : ℕ → ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.range (t+1),
    countProbability x t k * (countOracle x t k - d t k) ^ 2) / (T : ℝ)

def CountForecastAdmissible (d : ℕ → ℕ → ℝ) : Prop :=
  ∀ t k, d t k ∈ Set.Icc (-(1:ℝ)/2) (1/2)

def finiteValue (T : ℕ) : ℝ :=
  sInf ((fun d : ℕ → ℕ → ℝ ↦ sSup ((fun x ↦ finiteRisk T x d) '' Set.Icc 0 1))
    '' {d | CountForecastAdmissible d})

def finiteBayes (μ : Measure ℝ) (t k : ℕ) : ℝ :=
  (∫ x, countProbability x t k * countOracle x t k ∂μ) /
  (∫ x, countProbability x t k ∂μ)

def finiteBayesValue (T : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ x, finiteRisk T x (finiteBayes μ) ∂μ

def FinitePrior (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Icc (0:ℝ) 1)ᶜ = 0

def gaussianValue : ℝ :=
  sSup (gaussianBayesValue '' {μ | Prior μ})

def limitingMinimaxValue : ℝ :=
  sInf ((fun d : Forecast ↦ sSup ((fun a ↦ gaussianRisk a d) '' Set.Ici 0))
    '' {d | ForecastAdmissible d})

def isGaussianOptimalPrior (μ : Measure ℝ) : Prop :=
  Prior μ ∧ gaussianBayesValue μ = gaussianValue

def isFiniteOptimalPrior (T : ℕ) (μ : Measure ℝ) : Prop :=
  FinitePrior μ ∧ finiteBayesValue T μ = finiteValue T

def twoPointPrior (b w : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-w) • Measure.dirac 0 + ENNReal.ofReal w • Measure.dirac b

def saddleForecast (b w s z : ℝ) : ℝ :=
  Real.sinh (b * Real.sqrt s * z) /
    (2 * (Real.cosh (b * Real.sqrt s * z) + (1-w)/w * Real.exp (b^2*s/2)))

def J (a b w : ℝ) : ℝ := gaussianRisk a (saddleForecast b w)

def rootEquations (b w : ℝ) : Prop :=
  J b b w = J 0 b w ∧ deriv (fun a ↦ J a b w) b = 0

/-- Exact formalization target for the main published theorem, not a proof. -/
def publishedMainClaim : Prop :=
  Tendsto finiteValue atTop (𝓝 gaussianValue) ∧
  gaussianValue ∈ Set.Ioo (2850/100000) (2857/100000) ∧
  ∃ b w : ℝ,
    b ∈ Set.Ioo (2211/1000) (2212/1000) ∧
    w ∈ Set.Ioo (47865/100000) (47877/100000) ∧
    rootEquations b w ∧
    (∀ b' w' : ℝ, b' ∈ Set.Ioo (2211/1000) (2212/1000) →
      w' ∈ Set.Ioo (47865/100000) (47877/100000) → rootEquations b' w' →
      b'=b ∧ w'=w) ∧
    (∀ μ, isGaussianOptimalPrior μ ↔ μ = twoPointPrior b w) ∧
    limitingMinimaxValue = gaussianValue ∧
    ForecastAdmissible (gaussianBayes (twoPointPrior b w)) ∧
    (∀ a ≥ 0, gaussianRisk a (gaussianBayes (twoPointPrior b w)) ≤ gaussianValue) ∧
    ∃ B W : ℕ → ℝ, Tendsto B atTop (𝓝 b) ∧ Tendsto W atTop (𝓝 w) ∧
      ∀ᶠ T in atTop, 0 < B T ∧ B T ≤ Real.sqrt T ∧ 0 < W T ∧ W T < 1 ∧
        ∀ μ, isFiniteOptimalPrior T μ ↔
          μ = twoPointPrior (B T / Real.sqrt T) (W T)

/-- One-date Gaussian risk in the same normalization as the sequential risk,
with the normalized time parameter fixed at one. -/
def gaussianTerminalRisk (a : ℝ) (d : ℝ → ℝ) : ℝ :=
  ∫ z, gaussianMarginal a 1 z * (gaussianOracle a 1 z - d z)^2

def TerminalForecastAdmissible (d : ℝ → ℝ) : Prop :=
  Measurable d ∧ ∀ z, d z ∈ Set.Icc (-(1:ℝ)/2) (1/2)

def gaussianTerminalValue : ℝ :=
  sInf ((fun d : ℝ → ℝ ↦ sSup ((fun a ↦ gaussianTerminalRisk a d) '' Set.Ici 0))
    '' {d | TerminalForecastAdmissible d})

def IsGaussianTerminalMinimax (d : ℝ → ℝ) : Prop :=
  TerminalForecastAdmissible d ∧
    sSup ((fun a ↦ gaussianTerminalRisk a d) '' Set.Ici 0) = gaussianTerminalValue

def terminalCountRisk (t : ℕ) (x : ℝ) (d : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (t+1), countProbability x t k * (countOracle x t k-d k)^2

def CountTerminalForecastAdmissible (d : ℕ → ℝ) : Prop :=
  ∀ k, d k ∈ Set.Icc (-(1:ℝ)/2) (1/2)

def countTerminalValue (t : ℕ) : ℝ :=
  sInf ((fun d : ℕ → ℝ ↦ sSup ((fun x ↦ terminalCountRisk t x d) '' Set.Icc 0 1))
    '' {d | CountTerminalForecastAdmissible d})

def IsCountTerminalMinimax (t : ℕ) (d : ℕ → ℝ) : Prop :=
  CountTerminalForecastAdmissible d ∧
    sSup ((fun x ↦ terminalCountRisk t x d) '' Set.Icc 0 1) = countTerminalValue t

def repeatTerminalWorstCase (d : ℕ → ℕ → ℝ) (T : ℕ) : ℝ :=
  sSup ((fun x ↦ finiteRisk T x d) '' Set.Icc 0 1)

/-- Exact formalization target for the main comparison proposition, not a proof. -/
def publishedComparisonClaim : Prop :=
  0 < gaussianValue ∧ gaussianValue < gaussianTerminalValue ∧
  (∃ d, IsGaussianTerminalMinimax d) ∧
  (∀ d, IsGaussianTerminalMinimax d →
    gaussianValue < sSup ((fun a ↦ gaussianRisk a (fun _ ↦ d)) '' Set.Ici 0)) ∧
  (∀ d : ℕ → ℕ → ℝ, (∀ t > 0, IsCountTerminalMinimax t (d t)) →
    gaussianValue < Filter.liminf (repeatTerminalWorstCase d) atTop)

theorem integral_twoPointPrior (b w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (f : ℝ → ℝ) :
    (∫ a, f a ∂twoPointPrior b w) = (1-w)*f 0+w*f b := by
  have e₀ : Integrable f (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
  have e₁ : Integrable f (Measure.dirac b) := integrable_dirac (by simp)
  unfold twoPointPrior
  rw [integral_add_measure (e₀.smul_measure ENNReal.ofReal_ne_top)
    (e₁.smul_measure ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hw₁),
    smul_eq_mul]

theorem phi_pos (z : ℝ) : 0 < phi z := by
  unfold phi
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos))

theorem gaussianMarginal_pos (a s z : ℝ) : 0 < gaussianMarginal a s z :=
  mul_pos (mul_pos (phi_pos z) (Real.exp_pos _)) (Real.cosh_pos _)

theorem gaussianOracle_zero (s z : ℝ) : gaussianOracle 0 s z = 0 := by
  simp [gaussianOracle]

theorem gaussianMarginal_zero (s z : ℝ) : gaussianMarginal 0 s z = phi z := by
  simp [gaussianMarginal]

private theorem hyperbolic_fraction (g u c h w : ℝ) (hg : 0 < g)
    (hu : 0 < u) (hc : 0 < c) (hw₀ : 0 < w) (hw₁ : w < 1) :
    (w*(g*u*c)*(h/c/2))/((1-w)*g+w*(g*u*c)) =
      h/(2*(c+(1-w)/w*u⁻¹)) := by
  have hp : 0 < 1-w := sub_pos.mpr hw₁
  have hD : 0 < (1-w)*g+w*(g*u*c) :=
    add_pos (mul_pos hp hg) (mul_pos hw₀ (mul_pos (mul_pos hg hu) hc))
  have hD' : 0 < 2*(c+(1-w)/w*u⁻¹) :=
    mul_pos (by norm_num) (add_pos hc (mul_pos (div_pos hp hw₀) (inv_pos.mpr hu)))
  field_simp [ne_of_gt hg, ne_of_gt hu, ne_of_gt hc, ne_of_gt hw₀,
    ne_of_gt hD, ne_of_gt hD']
  ring

/-- The Gaussian posterior for the two-atom signal-strength prior is exactly
equation (6) of the paper. -/
theorem gaussianBayes_twoPointPrior (b w s z : ℝ)
    (hw₀ : 0 < w) (hw₁ : w < 1) :
    gaussianBayes (twoPointPrior b w) s z = saddleForecast b w s z := by
  unfold gaussianBayes
  rw [integral_twoPointPrior b w hw₀.le hw₁.le,
    integral_twoPointPrior b w hw₀.le hw₁.le]
  simp only [gaussianMarginal_zero, gaussianOracle_zero, mul_zero, zero_add]
  unfold gaussianMarginal gaussianOracle saddleForecast
  rw [Real.tanh_eq_sinh_div_cosh]
  have he : Real.exp (b ^ 2 * s / 2) = (Real.exp (-(b ^ 2 * s) / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [he]
  convert hyperbolic_fraction (phi z) (Real.exp (-(b ^ 2 * s) / 2))
    (Real.cosh (b * Real.sqrt s * z)) (Real.sinh (b * Real.sqrt s * z)) w
    (phi_pos z) (Real.exp_pos _) (Real.cosh_pos _) hw₀ hw₁ using 1
  ring

private def hyperbolicReport (e k : ℝ) : ℝ :=
  Real.sinh k / (2*(Real.cosh k+e))

private theorem hyperbolicReport_bound (e k : ℝ) (he : 0 ≤ e) :
    hyperbolicReport e k ∈ Set.Icc (-(1:ℝ)/2) (1/2) := by
  have hC := Real.cosh_pos k
  have hd : 0 < 2*(Real.cosh k+e) := by linarith
  have hS₁ : Real.sinh k < Real.cosh k := Real.sinh_lt_cosh k
  have hS₂ : -Real.sinh k < Real.cosh k := by
    simpa only [Real.sinh_neg, Real.cosh_neg] using (Real.sinh_lt_cosh (-k))
  constructor
  · unfold hyperbolicReport
    apply (le_div_iff₀ hd).2
    linarith
  · unfold hyperbolicReport
    apply (div_le_iff₀ hd).2
    linarith

private theorem hyperbolicReport_pos_deriv (e k : ℝ) (he : 0 ≤ e) :
    0 < deriv (hyperbolicReport e) k := by
  have dn : 0 < 2*(Real.cosh k+e) := by
    linarith [Real.cosh_pos k]
  have hd : HasDerivAt (fun z : ℝ ↦ 2*(Real.cosh z+e)) (2*Real.sinh k) k :=
    ((Real.hasDerivAt_cosh k).add_const e).const_mul 2
  have hq := (Real.hasDerivAt_sinh k).fun_div hd dn.ne'
  rw [show deriv (hyperbolicReport e) k = _ from hq.deriv]
  apply div_pos _ (sq_pos_of_ne_zero dn.ne')
  nlinarith [Real.cosh_sq_sub_sinh_sq k, mul_nonneg he (Real.cosh_pos k).le]

/-- Tail comparison: in the positively oriented Gaussian coupling, the
forecaster's squared state-error decreases under a right shift.
The Gaussian and time integrations, and the numerical tail bound, are
separate obligations. -/
theorem saddleReport_shift_stateError (a a' b w s z : ℝ) (ha : a ≤ a')
    (hb : 0 ≤ b) (hw₀ : 0 < w) (hw₁ : w < 1) :
    (1/2 - saddleForecast b w s (z+a'*Real.sqrt s))^2 ≤
      (1/2 - saddleForecast b w s (z+a*Real.sqrt s))^2 := by
  let e := (1-w)/w*Real.exp (b^2*s/2)
  have he : 0 ≤ e :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw₁.le) hw₀.le) (Real.exp_pos _).le
  let t := Real.sqrt s
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  let k := b * t * (z+a*t)
  let k' := b * t * (z+a'*t)
  have hkk : k ≤ k' := by
    dsimp [k,k']
    exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right ha ht) z)
      (mul_nonneg hb ht)
  have hm := (strictMono_of_deriv_pos (fun x ↦ hyperbolicReport_pos_deriv e x he)).monotone hkk
  have hh' := (hyperbolicReport_bound e k' he).2
  have hh := (hyperbolicReport_bound e k he).2
  change (1/2-hyperbolicReport e k')^2 ≤ (1/2-hyperbolicReport e k)^2
  have hp := mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ 1-hyperbolicReport e k-hyperbolicReport e k' by linarith)
  nlinarith

/-- The fair-bit likelihood prefactor multiplies the finite-profile risk in
the exact hyperbolic form used for S4's analytic differentiation. -/
theorem risk_hyperbolic_identity (k d : ℝ) :
    Real.cosh k * (Real.tanh k/2-d)^2 =
      (Real.cosh k-(Real.cosh k)⁻¹)/4+d^2*Real.cosh k-d*Real.sinh k := by
  have hc : Real.cosh k ≠ 0 := (Real.cosh_pos k).ne'
  have hp : Real.cosh k ^ 2 - Real.sinh k ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq k
  rw [Real.tanh_eq_sinh_div_cosh]
  calc
    _ = Real.sinh k ^ 2 / (4*Real.cosh k) + d^2*Real.cosh k-d*Real.sinh k := by
      field_simp [hc]
      ring
    _ = _ := by
      rw [show Real.sinh k^2 = Real.cosh k^2-1 by linarith]
      field_simp [hc]
      ring

/-- The Gaussian likelihood in the paper is the average of the two translated
unit-variance Gaussian likelihoods, not a separate unconstrained density. -/
theorem gaussianMarginal_eq_mixture (a s z : ℝ) (hs : 0 ≤ s) :
    gaussianMarginal a s z =
      (ProbabilityTheory.gaussianPDFReal (a*Real.sqrt s) 1 z +
       ProbabilityTheory.gaussianPDFReal (-(a*Real.sqrt s)) 1 z)/2 := by
  have E₁ : Real.exp (-(z^2)/2)*Real.exp (-(a^2*s)/2)*
      Real.exp (a*Real.sqrt s*z) = Real.exp (-(z-a*Real.sqrt s)^2/2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [show (z-a*Real.sqrt s)^2 = z^2-2*z*a*Real.sqrt s+a^2*(Real.sqrt s)^2 by ring,
      Real.sq_sqrt hs]
    ring
  have E₂ : Real.exp (-(z^2)/2)*Real.exp (-(a^2*s)/2)*
      Real.exp (-(a*Real.sqrt s*z)) = Real.exp (-(z+a*Real.sqrt s)^2/2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [show (z+a*Real.sqrt s)^2 = z^2+2*z*a*Real.sqrt s+a^2*(Real.sqrt s)^2 by ring,
      Real.sq_sqrt hs]
    ring
  unfold gaussianMarginal phi ProbabilityTheory.gaussianPDFReal
  rw [Real.cosh_eq]
  simp only [NNReal.coe_one, mul_one, sub_neg_eq_add]
  rw [← E₁, ← E₂]
  ring

theorem gaussianMarginal_integrable (a s : ℝ) (hs : 0 ≤ s) :
    Integrable (gaussianMarginal a s) := by
  have he : gaussianMarginal a s = fun z ↦
      (ProbabilityTheory.gaussianPDFReal (a*Real.sqrt s) 1 z +
       ProbabilityTheory.gaussianPDFReal (-(a*Real.sqrt s)) 1 z)/2 := by
    funext z
    exact gaussianMarginal_eq_mixture a s z hs
  rw [he]
  exact ((ProbabilityTheory.integrable_gaussianPDFReal _ _).add
    (ProbabilityTheory.integrable_gaussianPDFReal _ _)).div_const 2

theorem gaussianMarginal_integral (a s : ℝ) (hs : 0 ≤ s) :
    (∫ z, gaussianMarginal a s z) = 1 := by
  simp only [gaussianMarginal_eq_mixture a s _ hs]
  rw [integral_div, integral_add (ProbabilityTheory.integrable_gaussianPDFReal _ _)
    (ProbabilityTheory.integrable_gaussianPDFReal _ _),
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero]
  norm_num

theorem gaussianOracle_bounded (a s z : ℝ) :
    gaussianOracle a s z ∈ Set.Icc (-(1:ℝ)/2) (1/2) := by
  simpa [gaussianOracle, hyperbolicReport, Real.tanh_eq_sinh_div_cosh, div_div,
    mul_comm (Real.cosh _)] using
      hyperbolicReport_bound (0:ℝ) (a*Real.sqrt s*z) le_rfl

theorem gaussianRisk_bounded (a : ℝ) (d : Forecast)
    (hd : ∀ s z, d s z ∈ Set.Icc (-(1:ℝ)/2) (1/2)) :
    gaussianRisk a d ∈ Set.Icc (0:ℝ) 1 := by
  let f := fun s z ↦ gaussianMarginal a s z * (gaussianOracle a s z - d s z)^2
  change 0 ≤ (∫ s in (0:ℝ)..1, ∫ z, f s z) ∧ (∫ s in (0:ℝ)..1, ∫ z, f s z) ≤ 1
  have hfnonneg (s z : ℝ) : 0 ≤ f s z :=
    mul_nonneg (gaussianMarginal_pos a s z).le (sq_nonneg _)
  refine ⟨intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun s ↦ integral_nonneg (hfnonneg s)), ?_⟩
  have hu (s : ℝ) (hs : 0 ≤ s) : (∫ z, f s z) ≤ 1 := by
    by_cases H : Integrable (f s)
    · rw [← gaussianMarginal_integral a s hs]
      apply integral_mono H (gaussianMarginal_integrable a s hs)
      intro z
      have hl : -(1:ℝ) ≤ gaussianOracle a s z - d s z := by
        linarith [(gaussianOracle_bounded a s z).1, (hd s z).2]
      have hr : gaussianOracle a s z - d s z ≤ 1 := by
        linarith [(gaussianOracle_bounded a s z).2, (hd s z).1]
      have hq : (gaussianOracle a s z - d s z)^2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hr)
          (show 0 ≤ 1+(gaussianOracle a s z-d s z) by linarith)]
      dsimp only [f]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq (gaussianMarginal_pos a s z).le
    · simp [integral_undef H]
  by_cases H : IntervalIntegrable (fun s ↦ ∫ z, f s z) volume (0:ℝ) 1
  · calc
      _ ≤ (∫ _s in (0:ℝ)..1, (1:ℝ)) :=
        intervalIntegral.integral_mono_on zero_le_one H intervalIntegrable_const
          (fun s hs ↦ hu s hs.1)
      _ = _ := by simp
  · simp [intervalIntegral.integral_undef H]

/-- Bayes mean when there are two unnormalized component weights. -/
def weightedMean (u v x y : ℝ) : ℝ := (u*x+v*y)/(u+v)

/-- Pointwise square decomposition used in the two-atom Bayes calculation. -/
theorem weighted_square_decomposition (u v x y d : ℝ) (h : u + v ≠ 0) :
    u * (x-d)^2 + v * (y-d)^2 =
    (u*v)/(u+v) * (x-y)^2 + (u+v) * (weightedMean u v x y-d)^2 := by
  unfold weightedMean
  field_simp [h]
  ring

theorem two_point_bayes_contribution (m₀ m₁ w y : ℝ)
    (h : (1-w)*m₀+w*m₁ ≠ 0) :
    ((1-w)*m₀) * (0-weightedMean ((1-w)*m₀) (w*m₁) 0 y)^2 +
      (w*m₁) * (y-weightedMean ((1-w)*m₀) (w*m₁) 0 y)^2 =
    ((1-w)*w*m₀*m₁) / ((1-w)*m₀+w*m₁) * y^2 := by
  have e := weighted_square_decomposition ((1-w)*m₀) (w*m₁) 0 y
    (weightedMean ((1-w)*m₀) (w*m₁) 0 y) h
  rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at e
  calc
    _ = (((1-w)*m₀)*(w*m₁))/((1-w)*m₀+w*m₁)*(0-y)^2 := e
    _ = _ := by ring

/-- If a minimax forecast's risk is strictly below value away from a set of
contacts, every prior achieving that value assigns zero mass away from it.
This proves the contact implication, not the global risk certificate. -/
theorem prior_ae_on_contacts {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (j : α → ℝ) (V : ℝ) (C : Set α)
    (hj : Integrable j μ) (hbound : ∀ x, j x ≤ V)
    (hstrict : ∀ x, x ∉ C → j x < V) (hvalue : ∫ x, j x ∂μ = V) :
    ∀ᵐ x ∂μ, x ∈ C := by
  have hi : Integrable (fun x ↦ V-j x) μ := (integrable_const V).sub hj
  have hn : 0 ≤ᵐ[μ] (fun x ↦ V-j x) := ae_of_all μ fun x ↦ sub_nonneg.mpr (hbound x)
  have hz : (∫ x, (V-j x) ∂μ) = 0 := by
    rw [integral_sub (integrable_const V) hj, hvalue]
    simp
  have hz' : (fun x ↦ V-j x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  filter_upwards [hz'] with x hx
  by_contra h
  have hp := sub_pos.mpr (hstrict x h)
  exact (ne_of_gt hp) hx

/-- A probability carried by two distinct points is genuinely a two-atom
mixture, possibly with one coefficient zero. -/
theorem prior_eq_twoPointPrior_of_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : ℝ) (hb : b ≠ 0) (h : ∀ᵐ a ∂μ, a = 0 ∨ a = b) :
    ∃ w ∈ Set.Icc (0:ℝ) 1, μ = twoPointPrior b w := by
  let C : Set ℝ := {0} ∪ {b}
  have hC : MeasurableSet C := (measurableSet_singleton (0:ℝ)).union (measurableSet_singleton b)
  have hae : ∀ᵐ a ∂μ, a ∈ C := by simpa only [C, Set.mem_union, Set.mem_singleton_iff] using h
  have hdisj : Disjoint ({0}:Set ℝ) {b} := by simp [Ne.symm hb]
  have hmass : μ C = 1 := (mem_ae_iff_prob_eq_one hC).mp hae
  have hsum : μ {0} + μ {b} = 1 := by
    rw [← measure_union hdisj (measurableSet_singleton b)]
    exact hmass
  have hsumR : (μ ({0}: Set ℝ)).toReal + (μ ({b}: Set ℝ)).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]
    simp
  let w := (μ ({b}: Set ℝ)).toReal
  have hw : w ∈ Set.Icc (0:ℝ) 1 := ⟨ENNReal.toReal_nonneg, by
    change (μ ({b}: Set ℝ)).toReal ≤ 1
    have h : 0 ≤ (μ ({0}: Set ℝ)).toReal := ENNReal.toReal_nonneg
    linarith⟩
  refine ⟨w, hw, ?_⟩
  have hdecomp : μ = μ {0} • Measure.dirac 0 + μ {b} • Measure.dirac b := by
    calc
      μ = μ.restrict C := (Measure.restrict_eq_self_of_ae_mem hae).symm
      _ = μ.restrict ({0}: Set ℝ) + μ.restrict ({b}: Set ℝ) :=
        Measure.restrict_union hdisj (measurableSet_singleton b)
      _ = _ := by rw [Measure.restrict_singleton, Measure.restrict_singleton]
  have h0 : 1-w = (μ ({0}: Set ℝ)).toReal := by dsimp [w]; linarith
  simpa [twoPointPrior, h0, w, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hdecomp

/-- The real profile cannot attain a global maximum at two different points of
an interval of strict concavity. -/
theorem strictConcave_contacts_unique (j : ℝ → ℝ) (V : ℝ) (C : Set ℝ)
    (hc : StrictConcaveOn ℝ C j) (hbound : ∀ z ∈ C, j z ≤ V)
    {x y : ℝ} (hx : x ∈ C) (hy : y ∈ C) (hx' : j x = V) (hy' : j y = V) :
    x = y := by
  by_contra hne
  have hp : 0 < (1:ℝ)/2 := by norm_num
  have hsum : (1:ℝ)/2+(1:ℝ)/2=1 := by norm_num
  have hm := hc.1 hx hy hp.le hp.le hsum
  have hlt := hc.2 hx hy hne hp hp hsum
  have hle := hbound _ hm
  simp only [smul_eq_mul, hx', hy'] at hlt hle
  linarith

/-- Strict decrease from the left endpoint gives no other contact there. -/
theorem strictAnti_contact_zero (j : ℝ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : StrictAntiOn j (Set.Icc 0 ε))
    {x : ℝ} (hx : x ∈ Set.Icc 0 ε) (he : j x = j 0) : x = 0 := by
  exact h.injOn hx ⟨le_rfl,hε⟩ he

/-- A stationary point on a strictly concave interval is its unique maximum. -/
theorem strict_max_of_stationary (f : ℝ → ℝ) (C : Set ℝ)
    (hC : StrictConcaveOn ℝ C f) {b a : ℝ} (hb : b ∈ C) (ha : a ∈ C)
    (h : HasDerivAt f 0 b) (hne : a ≠ b) :
    f a < f b := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := hC.lt_slope_of_hasDerivAt ha hb hlt h
    rw [slope_def_field] at hs
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hs)
  · have hs := hC.slope_lt_of_hasDerivAt hb ha hgt h
    rw [slope_def_field] at hs
    have hden : 0 < a-b := sub_pos.mpr hgt
    exact sub_neg.mp ((div_neg_iff.mp hs).resolve_left (fun e ↦ not_lt_of_gt hden e.2)).1

/-- Given the strict risk bounds of the paper, every nonnegative strength other
than the two asserted contacts has a strict gap. This consumes, and does not
assert, the analytic and numerical inequalities of the certificate. -/
theorem contacts_of_piecewise_risk_bounds (f : ℝ → ℝ) (b : ℝ)
    (hbL : (18:ℝ)/10 ≤ b) (hbU : b ≤ (27:ℝ)/10)
    (h0 : f b = f 0)
    (hnear : StrictAntiOn f (Set.Icc 0 ((2:ℝ)/10)))
    (hconc : StrictConcaveOn ℝ (Set.Icc ((18:ℝ)/10) ((27:ℝ)/10)) f)
    (hd : HasDerivAt f 0 b)
    (hgap : ∀ a ∈ Set.Icc ((2:ℝ)/10) ((18:ℝ)/10) ∪
      Set.Icc ((27:ℝ)/10) ((55:ℝ)/10), f a < f 0)
    (htail : ∀ a ≥ (55:ℝ)/10, f a < f 0)
    {a : ℝ} (ha : 0 ≤ a) (ha0 : a ≠ 0) (hab : a ≠ b) :
    f a < f 0 := by
  by_cases hn : a ≤ (2:ℝ)/10
  · exact hnear ⟨le_rfl,by norm_num⟩ ⟨ha,hn⟩ (lt_of_le_of_ne ha (Ne.symm ha0))
  by_cases hL : a < (18:ℝ)/10
  · exact hgap a (Or.inl ⟨(lt_of_not_ge hn).le,hL.le⟩)
  by_cases hU : a ≤ (27:ℝ)/10
  · rw [← h0]
    exact strict_max_of_stationary f _ hconc ⟨hbL,hbU⟩ ⟨le_of_not_gt hL,hU⟩ hd hab
  by_cases hT : a ≤ (55:ℝ)/10
  · exact hgap a (Or.inr ⟨(lt_of_not_ge hU).le,hT⟩)
  exact htail a (lt_of_not_ge hT).le

/-- Exact terminal-date risk for one observation and unrestricted centered
reports at the two counts. -/
def oneRisk (x dm dp : ℝ) : ℝ :=
  ((-x/2-dm)^2+(x/2-dp)^2)/2

theorem oneDateQuarterUpper (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    oneRisk x (-1/4) (1/4) ≤ 1/16 := by
  unfold oneRisk
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]

theorem oneDateQuarterUnique (dm dp : ℝ)
    (h0 : oneRisk 0 dm dp ≤ 1/16) (h1 : oneRisk 1 dm dp ≤ 1/16) :
    dm = -1/4 ∧ dp = 1/4 := by
  have h := add_le_add h0 h1
  unfold oneRisk at h
  have hz : (dm+1/4)^2 + (dp-1/4)^2 ≤ 0 := by nlinarith
  have e₁ : (dm+1/4)^2 = 0 := by nlinarith [sq_nonneg (dm+1/4), sq_nonneg (dp-1/4)]
  have e₂ : (dp-1/4)^2 = 0 := by nlinarith [sq_nonneg (dm+1/4), sq_nonneg (dp-1/4)]
  constructor <;> nlinarith [sq_eq_zero_iff.mp e₁, sq_eq_zero_iff.mp e₂]

/-- Centered symmetric unanimous forecast at the two-observation terminal date. -/
def twoDateMinimaxReport : ℝ := 1 - Real.sqrt 2 / 2

theorem twoDateMinimaxReport_eq : twoDateMinimaxReport = 1-1/Real.sqrt 2 := by
  have h : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  unfold twoDateMinimaxReport
  field_simp [ne_of_gt h]
  nlinarith

theorem twoDateReport_pos : 0 < twoDateMinimaxReport := by
  have hs : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have h : Real.sqrt (2:ℝ) < 2 := by
    by_contra hn
    have hn' : 2 ≤ Real.sqrt (2:ℝ) := le_of_not_gt hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (Real.sqrt_nonneg 2)]
  unfold twoDateMinimaxReport
  linarith

theorem twoDateReport_lt_third : twoDateMinimaxReport < 1/3 := by
  have hs : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have h : (4:ℝ)/3 < Real.sqrt (2:ℝ) := by
    by_contra hn
    have hn' : Real.sqrt (2:ℝ) ≤ 4/3 := le_of_not_gt hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (Real.sqrt_nonneg 2)]
  unfold twoDateMinimaxReport
  linarith

theorem twoDateEndpointEquality :
    twoDateMinimaxReport^2 / 2 = (1/2-twoDateMinimaxReport)^2 := by
  have hs : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  unfold twoDateMinimaxReport
  nlinarith

/-- Exact terminal-date risk for two observations with zero tie report and
symmetric unanimous reports, as used in the finite illustration. -/
def twoRiskSymm (x d : ℝ) : ℝ :=
  x^2 / (2*(1+x^2))-d*x+d^2*(1+x^2)/2

theorem twoDateRisk_upper (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    twoRiskSymm x twoDateMinimaxReport ≤ twoDateMinimaxReport^2 / 2 := by
  let b := twoDateMinimaxReport
  change twoRiskSymm x b ≤ b^2/2
  have h1 : x^2/(2*(1+x^2)) ≤ x/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(1+x^2))).2
    nlinarith [mul_nonneg hx0 (sq_nonneg (x-1))]
  have h2 : b^2*x^2 ≤ b^2*x :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]) (sq_nonneg b)
  have h3 : (1:ℝ)/4-b+b^2/2 = 0 := by
    have e := twoDateEndpointEquality
    change b^2/2 = (1/2-b)^2 at e
    nlinarith
  have h4 : x/4-b*x+b^2*x/2 = 0 := by
    calc
      _ = x*((1:ℝ)/4-b+b^2/2) := by ring
      _ = 0 := by rw [h3, mul_zero]
  unfold twoRiskSymm
  nlinarith

/-- Risk for all three centered count reports, without imposing symmetry. -/
def twoRisk (x dm dz dp : ℝ) : ℝ :=
  (1+x^2)/4 * ((-x/(1+x^2)-dm)^2+(x/(1+x^2)-dp)^2) +
    (1-x^2)/2 * dz^2

theorem twoRisk_symm (x d : ℝ) :
    twoRisk x (-d) 0 d = twoRiskSymm x d := by
  have h : 1+x^2 ≠ 0 := ne_of_gt (by positivity)
  unfold twoRisk twoRiskSymm
  field_simp [h]
  ring

theorem twoDateMinimaxUnique (dm dz dp : ℝ)
    (h0 : twoRisk 0 dm dz dp ≤ twoDateMinimaxReport^2/2)
    (h1 : twoRisk 1 dm dz dp ≤ twoDateMinimaxReport^2/2) :
    dm = -twoDateMinimaxReport ∧ dz = 0 ∧ dp = twoDateMinimaxReport := by
  let b := twoDateMinimaxReport
  change twoRisk 0 dm dz dp ≤ b^2/2 at h0
  change twoRisk 1 dm dz dp ≤ b^2/2 at h1
  change dm = -b ∧ dz = 0 ∧ dp = b
  have e := twoDateEndpointEquality
  change b^2/2 = (1/2-b)^2 at e
  have hb : 0 < b := twoDateReport_pos
  have hb' : b < 1/2 := lt_trans twoDateReport_lt_third (by norm_num)
  norm_num [twoRisk] at h0 h1
  let q := (dp-dm)/2
  have q0 : q^2 ≤ b^2 := by
    dsimp [q]
    nlinarith [sq_nonneg (dm+dp), sq_nonneg dz]
  have q1 : (1/2-q)^2 ≤ (1/2-b)^2 := by
    dsimp [q]
    nlinarith [sq_nonneg (dm+dp)]
  have q_le : q ≤ b := by
    by_contra hn
    have hp : b < q := lt_of_not_ge hn
    have hprod := mul_pos (sub_pos.mpr hp) (show 0 < q+b by linarith)
    nlinarith
  have b_le : b ≤ q := by
    by_contra hn
    have hp : q < b := lt_of_not_ge hn
    have hprod := mul_pos (sub_pos.mpr hp) (show 0 < 1-b-q by linarith)
    nlinarith
  have hq : q = b := le_antisymm q_le b_le
  have hdp : dp = 2*b + dm := by dsimp [q] at hq; linarith
  rw [hdp] at h0
  have hd : (dm+b)^2 = 0 := by nlinarith [sq_nonneg (dm+b), sq_nonneg dz]
  have hz : dz^2 = 0 := by nlinarith [sq_nonneg (dm+b), sq_nonneg dz]
  exact ⟨by linarith [sq_eq_zero_iff.mp hd], sq_eq_zero_iff.mp hz, by linarith [sq_eq_zero_iff.mp hd]⟩

/-- The one-date illustration is the specialization of the count model at
one observation, rather than a separate risk definition. -/
theorem terminalCountRisk_one (x : ℝ) (d : ℕ → ℝ) :
    terminalCountRisk 1 x d = oneRisk x (d 0) (d 1) := by
  norm_num [terminalCountRisk, Finset.sum_range_succ, countProbability, countOracle,
    countLikelihood, Nat.choose, oneRisk]
  ring_nf

/-- The two-date risk formula is the specialization of the count model at two
observations, including both unanimous counts and the tied count. -/
theorem terminalCountRisk_two (x : ℝ) (d : ℕ → ℝ) :
    terminalCountRisk 2 x d = twoRisk x (d 0) (d 1) (d 2) := by
  norm_num [terminalCountRisk, Finset.sum_range_succ, countProbability, countOracle,
    countLikelihood, Nat.choose, twoRisk]
  ring_nf

/-- Endpoint risks certify the global one-observation minimax lower bound
against every pair of centered reports. -/
theorem oneDateLower (dm dp : ℝ) :
    (1:ℝ)/16 ≤ terminalCountRisk 1 0 (fun k ↦ if k=0 then dm else dp) ∨
    (1:ℝ)/16 ≤ terminalCountRisk 1 1 (fun k ↦ if k=0 then dm else dp) := by
  rw [terminalCountRisk_one, terminalCountRisk_one]
  norm_num
  by_contra h
  push_neg at h
  have e := oneDateQuarterUnique dm dp h.1.le h.2.le
  rw [e.1, e.2] at h
  norm_num [oneRisk] at h

/-- Endpoint risks certify the minimax lower bound at date two without
restricting the competing forecast to symmetric reports. -/
theorem twoDateLower (d : ℕ → ℝ) :
    twoDateMinimaxReport^2/2 ≤ terminalCountRisk 2 0 d ∨
    twoDateMinimaxReport^2/2 ≤ terminalCountRisk 2 1 d := by
  rw [terminalCountRisk_two, terminalCountRisk_two]
  by_contra h
  push_neg at h
  have e := twoDateMinimaxUnique (d 0) (d 1) (d 2) h.1.le h.2.le
  rw [e.1, e.2.1, e.2.2, twoRisk_symm] at h
  simp only [twoRiskSymm] at h
  norm_num at h

/-- Abstract moments of a common strength on `[0,1]` satisfy the hypothesis
`second ≤ first`. A common prior cannot rationalize both fixed-date rules. -/
theorem noCommonPriorMoment (first second : ℝ) (hsecond : 0 ≤ second)
    (horder : second ≤ first) (hfirst : first/2 = 1/4) :
    first/(1+second) ≠ twoDateMinimaxReport := by
  have hden : 0 < 1+second := by linarith
  have hlower : (1:ℝ)/3 ≤ first/(1+second) := by
    apply (le_div_iff₀ hden).2
    linarith
  exact ne_of_gt (lt_of_lt_of_le twoDateReport_lt_third hlower)

/-- Exact rational enclosure of the Gaussian normalizer, before floating-point
rounding (a supporting numerical lemma, not the quadrature check). -/
theorem gaussianNormalizer_rational_bounds :
    (3989422804014326:ℝ)/10000000000000000 < (Real.sqrt (2*Real.pi))⁻¹ ∧
      (Real.sqrt (2*Real.pi))⁻¹ < (3989422804014328:ℝ)/10000000000000000 := by
  let l : ℝ := 3989422804014326/10000000000000000
  let u : ℝ := 3989422804014328/10000000000000000
  let c := Real.sqrt (2*Real.pi)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  have hl : 0 < l := by dsimp [l]; norm_num
  have hu : 0 < u := by dsimp [u]; norm_num
  have hc2 : c^2 = 2*Real.pi := by exact Real.sq_sqrt (by positivity)
  have H₁ : (l*c)^2 < 1 := by
    rw [mul_pow, hc2]
    dsimp [l]
    nlinarith only [Real.pi_lt_d20]
  have H₂ : 1 < (u*c)^2 := by
    rw [mul_pow, hc2]
    dsimp [u]
    nlinarith only [Real.pi_gt_d20]
  have h₁ : l*c < 1 := by
    by_contra h
    have hh : 1 ≤ l*c := le_of_not_gt h
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ l*c+1 by positivity)]
  have h₂ : 1 < u*c := by
    by_contra h
    have hh : u*c ≤ 1 := le_of_not_gt h
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ u*c+1 by positivity)]
  change l < c⁻¹ ∧ c⁻¹ < u
  rw [← one_div]
  exact ⟨(lt_div_iff₀ hc).2 h₁,(div_lt_iff₀ hc).2 h₂⟩

/-- Exact analytic error of the degree-24 exponential approximation on [-2,2].
No use of binary64 arithmetic is hidden in this bound. -/
theorem real_exp_degree24_error (y : ℝ) (hy : |y| ≤ 2) :
    |Real.exp y - ∑ n ∈ Finset.range 25, y^n/n.factorial| <
      (2:ℝ)/100000000000000000 := by
  have hy₀ : ‖(y:ℂ)‖ / ((25:ℕ).succ : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real]
    norm_num
    linarith
  have Hb : |Real.exp y - ∑ n ∈ Finset.range 25, y^n/n.factorial| ≤
      |y| ^ 25 / ((25:ℕ).factorial : ℝ) * 2 := by
    convert Complex.exp_bound' (n := 25) hy₀ using 2 <;> norm_cast
  calc
    _ ≤ |y| ^ 25 / ((25:ℕ).factorial : ℝ) * 2 := Hb
    _ ≤ (2:ℝ)^25 / ((25:ℕ).factorial : ℝ) * 2 := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 25) (by positivity))
        (by norm_num)
    _ < _ := by norm_num [Nat.factorial]

#print axioms gaussianBayes_twoPointPrior
#print axioms gaussianMarginal_integral
#print axioms gaussianRisk_bounded
#print axioms risk_hyperbolic_identity
#print axioms prior_eq_twoPointPrior_of_ae
#print axioms contacts_of_piecewise_risk_bounds
#print axioms oneDateLower
#print axioms twoDateLower
#print axioms gaussianNormalizer_rational_bounds
#print axioms real_exp_degree24_error

end MathProofs.SequentialRobustLearning
