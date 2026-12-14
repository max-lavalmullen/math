import MathProofs.SequentialCauchyPanel
import MathProofs.SequentialQuadratureTransfer

/-! The concrete rational twenty-point panel rule has a rigorous error
bound for any disk-certified analytic real slice. -/
open scoped Topology BigOperators NNReal ENNReal
open Set Filter MeasureTheory Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section

def affinePanelRule (c h : ℝ) (g : ℝ → ℝ) : ℝ :=
  h*rationalPanelRule (fun x ↦ g (c+h*x))

theorem rationalPanelRule_error_analytic {F : ℂ → ℂ} {c h M : ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hh : 0 ≤ h) (hRatio : h/(r:ℝ) ≤ 9/20) (hM : 0 ≤ M)
    (hF : DiffContOnCl ℂ F (Metric.ball (c:ℂ) r))
    (hCircle : ∀ z ∈ Metric.sphere (c:ℂ) r, ‖F z‖ ≤ M)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1:ℝ) 1)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, f x = (F ((c:ℂ)+(h*x:ℝ))).re) :
    |(∫ x in (-1:ℝ)..1, f x) - rationalPanelRule f| ≤ M/10^13 := by
  have hR : (0:ℝ) < r := hr
  have hlt : h < (r:ℝ) := (div_lt_one hR).mp (hRatio.trans_lt (by norm_num))
  let q := h/(r:ℝ)
  have hq₀ : 0 ≤ q := div_nonneg hh hR.le
  have hq₁ : q ≤ 1 := hRatio.trans (by norm_num)
  let b (m : ℕ) := (diskTaylorCoeff F c (r:ℝ) h m).re
  have hB (m : ℕ) (_ : m < 40) : |b m| ≤ M := by
    have H := diskTaylorCoeff_bound hR hh hM hCircle m
    have hPow : q^m ≤ 1 := by simpa using pow_le_pow_left₀ hq₀ hq₁ m
    exact (Complex.abs_re_le_norm _).trans (H.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow hM))
  have hApprox (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      |f x-panelPolynomial b 40 x| ≤ M*q^40/(1-q) := by
    rw [he x hx,panelPolynomial]
    exact diskTaylor_panel_error hr hF hh hlt hM hCircle (abs_le.mpr hx) 40
  have hG := rationalPanelRule_error_of_polynomial b hf hB hApprox
  refine hG.trans ?_
  have hD₀ : 0 < 1-(9/20:ℝ) := by norm_num
  have hD₁ : 1-(9/20:ℝ) ≤ 1-q := sub_le_sub_left hRatio 1
  have hPow := pow_le_pow_left₀ hq₀ hRatio 40
  have hm := div_le_div₀ (by positivity : 0 ≤ M*(9/20:ℝ)^40)
    (mul_le_mul_of_nonneg_left hPow hM) hD₀ hD₁
  calc
    _ ≤ 4*(M*(9/20)^40/(1-9/20))+40*M/10^26 := by linarith only [hm]
    _ = M*(4*(9/20)^40/(1-9/20)+40/10^26) := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by norm_num) hM

theorem affinePanelRule_error_analytic {F : ℂ → ℂ} {c h M : ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hh : 0 ≤ h) (hRatio : h/(r:ℝ) ≤ 9/20) (hM : 0 ≤ M)
    (hF : DiffContOnCl ℂ F (Metric.ball (c:ℂ) r))
    (hCircle : ∀ z ∈ Metric.sphere (c:ℂ) r, ‖F z‖ ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g)
    (he : ∀ y ∈ Icc (c-h) (c+h), g y = (F (y:ℂ)).re) :
    |(∫ x in (c-h)..(c+h), g x) - affinePanelRule c h g| ≤ h*M/10^13 := by
  let f := fun x ↦ g (c+h*x)
  have hf : Continuous f := hg.comp (by fun_prop)
  have hErr := rationalPanelRule_error_analytic hr hh hRatio hM hF hCircle (hf.intervalIntegrable (-1) 1)
    (f := f) (by
      intro x hx
      have hm : c+h*x ∈ Icc (c-h) (c+h) := by
        have h₁ := mul_le_mul_of_nonneg_left hx.1 hh
        have h₂ := mul_le_mul_of_nonneg_left hx.2 hh
        exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
      simpa only [f,Complex.ofReal_add] using he _ hm)
  have hI : (∫ x in (c-h)..(c+h), g x) = h*(∫ x in (-1:ℝ)..1, f x) := by
    simpa [f,smul_eq_mul,sub_eq_add_neg] using
      (intervalIntegral.smul_integral_comp_add_mul (f := g) (a := (-1:ℝ)) (b := 1) h c).symm
  rw [hI,affinePanelRule,←mul_sub,abs_mul,abs_of_nonneg hh]
  exact (mul_le_mul_of_nonneg_left hErr hh).trans_eq (by ring)

#print axioms rationalPanelRule_error_analytic
#print axioms affinePanelRule_error_analytic
end
end MathProofs.SequentialRobustLearning
