import MathProofs.SequentialTensorQuadrature
import MathProofs.SequentialLongMomentTransferW44
open scoped Topology BigOperators NNReal ENNReal
open Set Filter MeasureTheory Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
theorem rationalPanelRule_error_analytic_long_w44 {F : ℂ → ℂ} {c h M : ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hh : 0 ≤ h) (hRatio : h/(r:ℝ) ≤ 4/5) (hM : 0 ≤ M)
    (hF : DiffContOnCl ℂ F (Metric.ball (c:ℂ) r))
    (hCircle : ∀ z ∈ Metric.sphere (c:ℂ) r, ‖F z‖ ≤ M)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1:ℝ) 1)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, f x = (F ((c:ℂ)+(h*x:ℝ))).re) :
    |(∫ x in (-1:ℝ)..1, f x) - rationalPanelRule f| ≤ M/10^10 := by
  have hR : (0:ℝ) < r := hr
  have hlt : h < (r:ℝ) := (div_lt_one hR).mp (hRatio.trans_lt (by norm_num))
  let q := h/(r:ℝ)
  have hq₀ : 0 ≤ q := div_nonneg hh hR.le
  have hq₁ : q ≤ 1 := hRatio.trans (by norm_num)
  let b (m : ℕ) := (diskTaylorCoeff F c (r:ℝ) h m).re
  have hB (m : ℕ) (_ : m < 120) : |b m| ≤ M*(4/5:ℝ)^m := by
    have H := diskTaylorCoeff_bound hR hh hM hCircle m
    have hPow := pow_le_pow_left₀ hq₀ hRatio m
    exact (Complex.abs_re_le_norm _).trans (H.trans (mul_le_mul_of_nonneg_left hPow hM))
  have hApprox (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      |f x-panelPolynomial b 120 x| ≤ M*q^120/(1-q) := by
    rw [he x hx,panelPolynomial]
    exact diskTaylor_panel_error hr hF hh hlt hM hCircle (abs_le.mpr hx) 120
  have hG := rationalPanelRule_error_of_polynomial_long_w44 b hf hM hB hApprox
  refine hG.trans ?_
  have hD₀ : 0 < 1-(4/5:ℝ) := by norm_num
  have hD₁ : 1-(4/5:ℝ) ≤ 1-q := sub_le_sub_left hRatio 1
  have hPow := pow_le_pow_left₀ hq₀ hRatio 120
  have hm := div_le_div₀ (by positivity : 0 ≤ M*(4/5:ℝ)^120)
    (mul_le_mul_of_nonneg_left hPow hM) hD₀ hD₁
  calc
    _ ≤ 4*(M*(4/5)^120/(1-4/5))+5*M/10^12 := by linarith only [hm]
    _ = M*(4*(4/5)^120/(1-4/5)+5/10^12) := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by norm_num) hM

theorem affinePanelRule_error_analytic_long_w44 {F : ℂ → ℂ} {c h M : ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hh : 0 ≤ h) (hRatio : h/(r:ℝ) ≤ 4/5) (hM : 0 ≤ M)
    (hF : DiffContOnCl ℂ F (Metric.ball (c:ℂ) r))
    (hCircle : ∀ z ∈ Metric.sphere (c:ℂ) r, ‖F z‖ ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g)
    (he : ∀ y ∈ Icc (c-h) (c+h), g y = (F (y:ℂ)).re) :
    |(∫ x in (c-h)..(c+h), g x) - affinePanelRule c h g| ≤ h*M/10^10 := by
  let f := fun x ↦ g (c+h*x)
  have hf : Continuous f := hg.comp (by fun_prop)
  have hErr := rationalPanelRule_error_analytic_long_w44 hr hh hRatio hM hF hCircle (hf.intervalIntegrable (-1) 1)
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

def HasLongPanelExtensionW44 (g : ℝ → ℝ) (c h M : ℝ) : Prop :=
  ∃ (r : ℝ≥0) (F : ℂ → ℂ), 0 < r ∧ h/(r:ℝ) ≤ 4/5 ∧
    DiffContOnCl ℂ F (Metric.ball (c:ℂ) r) ∧
    (∀ z ∈ Metric.sphere (c:ℂ) r, ‖F z‖ ≤ M) ∧
    (∀ y ∈ Icc (c-h) (c+h), g y = (F (y:ℂ)).re)

theorem compositePanelRule_error_long_w44 {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} (hg : Continuous g)
    (hE : ∀ j < n, HasLongPanelExtensionW44 g (panelCenter a b n j) (panelStep a b n/2) M) :
    |(∫ x in a..b, g x)-compositePanelRule a b n g| ≤ (b-a)*M/(2*10^10) := by
  have hs : 0 ≤ panelStep a b n/2 :=
    div_nonneg (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)) (by norm_num)
  have hLoc (j : ℕ) (hj : j < n) :
      |(∫ x in panelPoint a b n j..panelPoint a b n (j+1), g x) -
        affinePanelRule (panelCenter a b n j) (panelStep a b n/2) g| ≤
        (panelStep a b n/2)*M/10^10 := by
    obtain ⟨r,F,hr,hR,hF,hC,hgF⟩ := hE j hj
    rw [panelPoint_center a b n j,panelPoint_succ_center]
    exact affinePanelRule_error_analytic_long_w44 hr hs hR hM hF hC hg hgF
  have hI := intervalIntegral.sum_integral_adjacent_intervals
    (a := panelPoint a b n) (μ := volume) (n := n) (fun j _ ↦ hg.intervalIntegrable _ _)
  rw [panelPoint_first,panelPoint_last a b hn] at hI
  rw [← hI, compositePanelRule,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j hj ↦
    hLoc j (Finset.mem_range.mp hj)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,panelStep]
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring


theorem tensorPanelRule_error_long_w44 {a b c d Mx My : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hMx : 0 ≤ Mx) (hMy : 0 ≤ My) {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hx : ∀ y ∈ Icc c d, ∀ j < nx,
      HasLongPanelExtensionW44 (fun x ↦ f (x,y)) (panelCenter a b nx j) (panelStep a b nx/2) Mx)
    (hy : ∀ x ∈ Icc a b, ∀ j < ny,
      HasLongPanelExtensionW44 (fun y ↦ f (x,y)) (panelCenter c d ny j) (panelStep c d ny/2) My) :
    |(∫ x in a..b, ∫ y in c..d, f (x,y)) -
      compositePanelRule a b nx (fun x ↦ compositePanelRule c d ny (fun y ↦ f (x,y)))| ≤
      (b-a)*(d-c)*(Mx+My)/(2*10^10) := by
  let g (x y : ℝ) := f (x,y)
  let I₁ (x : ℝ) := ∫ y in c..d, g x y
  let T₁ (x : ℝ) := compositePanelRule c d ny (g x)
  let I₂ (y : ℝ) := ∫ x in a..b, g x y
  let T₂ (y : ℝ) := compositePanelRule a b nx (fun x ↦ g x y)
  have hGx (y : ℝ) : Continuous (fun x ↦ g x y) := hf.comp (continuous_id.prodMk continuous_const)
  have hGy (x : ℝ) : Continuous (g x) := hf.comp (continuous_const.prodMk continuous_id)
  have hT : Continuous T₁ := continuous_compositePanelRule_param hGx
  have hbound (x : ℝ) (hx' : x ∈ Icc a b) :
      |I₁ x-T₁ x| ≤ (d-c)*My/(2*10^10) :=
    compositePanelRule_error_long_w44 hcd hMy hny (hGy x) (hy x hx')
  have hbound' (y : ℝ) (hy' : y ∈ Icc c d) :
      |I₂ y-T₂ y| ≤ (b-a)*Mx/(2*10^10) :=
    compositePanelRule_error_long_w44 hab hMx hnx (hGx y) (hx y hy')
  have H₀ : |(∫ x in a..b, I₁ x)-(∫ x in a..b,T₁ x)| ≤
      (d-c)*My/(2*10^10)*(b-a) := by
    rw [←intervalIntegral.integral_sub (intervalIntegrable_iterated_of_continuous hab hcd hf)
      (hT.intervalIntegrable _ _)]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := fun x ↦ I₁ x-T₁ x) (C := (d-c)*My/(2*10^10))
      (fun x hx' ↦ by
        rw [uIoc_of_le hab] at hx'
        rw [Real.norm_eq_abs]
        exact hbound x ⟨hx'.1.le,hx'.2⟩)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using H
  have H₁ : |(∫ x in a..b,T₁ x)-compositePanelRule a b nx T₁| ≤
      (d-c)*((b-a)*Mx/(2*10^10)) := by
    rw [show (∫ x in a..b,T₁ x) = compositePanelRule c d ny I₂ from
      integral_compositePanelRule_comm _ _ _ _ _ hGx]
    have hEq : compositePanelRule a b nx T₁ = compositePanelRule c d ny T₂ := by
      unfold T₁ T₂
      simp_rw [compositePanelRule_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro jy _
      apply Finset.sum_congr rfl
      intro jx _
      ring
    rw [hEq]
    exact compositePanelRule_diff_le hcd hny hbound'
  change |(∫ x in a..b,I₁ x)-compositePanelRule a b nx T₁| ≤ _
  rw [show (∫ x in a..b,I₁ x)-compositePanelRule a b nx T₁ =
    ((∫ x in a..b,I₁ x)-(∫ x in a..b,T₁ x)) +
    ((∫ x in a..b,T₁ x)-compositePanelRule a b nx T₁) by ring]
  exact (abs_add_le ..).trans ((add_le_add H₀ H₁).trans_eq (by ring))

#print axioms tensorPanelRule_error_long_w44
end
end MathProofs.SequentialRobustLearning
