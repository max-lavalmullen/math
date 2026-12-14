import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A certified real polynomial approximation on a panel inside a complex
Cauchy disk. The coefficient and truncation bounds depend only on the
circle norm bound and radius ratio, not on derivative tables. -/
open scoped Topology BigOperators NNReal ENNReal
open Set Filter MeasureTheory Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section

def diskTaylorCoeff (f : ℂ → ℂ) (c : ℂ) (r h : ℝ) (n : ℕ) : ℂ :=
  cauchyPowerSeries f c r n (fun _ ↦ (h:ℂ))

theorem diskTaylorCoeff_abs_eq (f : ℂ → ℂ) (c : ℂ) (r h x : ℝ) (n : ℕ) :
    cauchyPowerSeries f c r n (fun _ ↦ ((h*x:ℝ):ℂ)) =
      diskTaylorCoeff f c r h n * (x:ℂ)^n := by
  simp only [diskTaylorCoeff,cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply,
    Fin.prod_const,Complex.ofReal_mul,mul_pow,smul_eq_mul]
  ring

theorem cauchy_circle_coeff_bound {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hc : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖cauchyPowerSeries f c r n‖ ≤ M * r⁻¹ ^ n := by
  have hm : ∀ θ : ℝ, ‖f (circleMap c r θ)‖ ≤ M := fun θ ↦
    hc _ (circleMap_mem_sphere c hr.le θ)
  have hi : (∫ θ in (0:ℝ)..(2*Real.pi), ‖f (circleMap c r θ)‖) ≤ 2*Real.pi*M := by
    let g (θ : ℝ) := ‖f (circleMap c r θ)‖
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 2*Real.pi) (f := g) (C := M)
      (fun θ _ ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact hm θ)
    refine (le_abs_self _).trans ?_
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg Real.two_pi_pos.le] at h
    simpa only [g,mul_comm] using h
  have hp : 0 < 2*Real.pi := by positivity
  refine (norm_cauchyPowerSeries_le f c r n).trans ?_
  rw [abs_of_pos hr]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr hr.le) _)
  rw [←div_eq_inv_mul]
  exact (div_le_iff₀ hp).mpr (by linarith only [hi])

theorem diskTaylorCoeff_bound {f : ℂ → ℂ} {c : ℂ} {r h M : ℝ} (hr : 0 < r)
    (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hc : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖diskTaylorCoeff f c r h n‖ ≤ M*(h/r)^n := by
  unfold diskTaylorCoeff
  calc
    _ ≤ ‖cauchyPowerSeries f c r n‖ * ∏ _j : Fin n, ‖(h:ℂ)‖ :=
      (cauchyPowerSeries f c r n).le_opNorm _
    _ ≤ (M*r⁻¹^n)*h^n := by
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh,Fin.prod_const,Finset.card_fin]
      exact mul_le_mul_of_nonneg_right (cauchy_circle_coeff_bound hr hc n) (pow_nonneg hh _)
    _ = _ := by rw [div_eq_mul_inv,mul_pow]; ring

/-- A generic norm bound on the tail of a power series dominated by a
geometric series. -/
theorem geometric_prefix_error {g : ℕ → ℂ} {v : ℂ} (hg : HasSum g v)
    {M q : ℝ} (hM : 0 ≤ M) (hq : q ∈ Ico 0 1)
    (hn : ∀ n, ‖g n‖ ≤ M*q^n) (N : ℕ) :
    ‖v - ∑ n ∈ Finset.range N, g n‖ ≤ M*q^N/(1-q) := by
  have hg' := hg.summable
  rw [←hg.tsum_eq,←hg'.sum_add_tsum_nat_add N,add_sub_cancel_left]
  have hsum : Summable (fun n : ℕ ↦ ‖g (n+N)‖) := Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using hn (n+N))
    ((summable_geometric_of_lt_one hq.1 hq.2).mul_left (M*q^N))
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  have hs := hsum.tsum_le_tsum (g := fun n : ℕ ↦ (M*q^N)*q^n)
    (fun n ↦ by simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using hn (n+N))
    ((summable_geometric_of_lt_one hq.1 hq.2).mul_left (M*q^N))
  simpa only [tsum_mul_left,tsum_geometric_of_lt_one hq.1 hq.2,div_eq_mul_inv] using hs

theorem diskTaylor_panel_error {f : ℂ → ℂ} {c : ℂ} {r : ℝ≥0} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (Metric.ball c r)) {h M : ℝ}
    (hh : 0 ≤ h) (hq : h < r) (hM : 0 ≤ M)
    (hc : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M)
    {x : ℝ} (hx : |x| ≤ 1) (N : ℕ) :
    |(f (c+(h*x:ℝ))).re -
      ∑ n ∈ Finset.range N, (diskTaylorCoeff f c r h n).re*x^n| ≤
      M*(h/r)^N/(1-h/r) := by
  have hR : (0:ℝ) < r := hr
  have hq' : h / (r:ℝ) ∈ Ico 0 1 := ⟨div_nonneg hh hR.le,(div_lt_one hR).mpr hq⟩
  have hw' : ‖((h*x:ℝ):ℂ)‖ < (r:ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh]
    exact (by simpa using mul_le_mul_of_nonneg_left hx hh : h*|x| ≤ h).trans_lt hq
  have hw : ((h*x:ℝ):ℂ) ∈ EMetric.ball 0 (r:ℝ≥0∞) := by
    simpa only [mem_emetric_ball_zero_iff,enorm_lt_coe] using hw'
  have H := (hf.hasFPowerSeriesOnBall hr).hasSum hw
  simp_rw [diskTaylorCoeff_abs_eq f c r h x] at H
  have hBound (n : ℕ) : ‖diskTaylorCoeff f c r h n * (x:ℂ)^n‖ ≤ M*(h/r)^n := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have hPow : |x|^n ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx n
    have hProd := mul_le_mul_of_nonneg_left hPow (norm_nonneg (diskTaylorCoeff f c r h n))
    exact (by simpa only [mul_one] using hProd :
      ‖diskTaylorCoeff f c r h n‖ * |x|^n ≤ ‖diskTaylorCoeff f c r h n‖).trans
      (diskTaylorCoeff_bound hR hh hM hc n)
  have hTail := geometric_prefix_error H hM hq' hBound N
  have hRe := Complex.abs_re_le_norm (f (c+(h*x:ℝ)) -
      ∑ n ∈ Finset.range N, diskTaylorCoeff f c r h n * (x:ℂ)^n)
  have he : (f (c+(h*x:ℝ)) - ∑ n ∈ Finset.range N, diskTaylorCoeff f c r h n * (x:ℂ)^n).re =
      (f (c+(h*x:ℝ))).re - ∑ n ∈ Finset.range N, (diskTaylorCoeff f c r h n).re*x^n := by
    rw [Complex.sub_re,Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [←Complex.ofReal_pow,Complex.re_mul_ofReal]
  rw [←he]
  exact hRe.trans hTail

#print axioms cauchy_circle_coeff_bound
#print axioms diskTaylor_panel_error
end
end MathProofs.SequentialRobustLearning
