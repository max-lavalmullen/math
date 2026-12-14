import MathProofs.SequentialGaussianGapWeightDerivative
import MathProofs.SequentialGaussianGapShortTransfer
import MathProofs.SequentialDarbouxBoxes

open scoped BigOperators
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning

noncomputable section
set_option maxHeartbeats 1200000

private theorem realAppendixKernel_jet_eq (i : Fin 3) (a b w u z : ℝ) :
    realAppendixKernel ⟨i.val,by omega⟩ a b w u z = 2*u*positiveLossJet i a b w u z := by
  simp only [realAppendixKernel,dif_pos i.isLt]

private theorem realAppendixKernel_jet_eq_saddle (i : Fin 3) (a b w u z : ℝ) (hu : 0 ≤ u) :
    realAppendixKernel ⟨i.val,by omega⟩ a b w u z = (4*u)*saddleLossKernel i a b w (u^2,z) := by
  rw [realAppendixKernel_jet_eq]
  simp only [positiveLossJet,saddleLossKernel,Real.sqrt_sq hu]
  split_ifs <;> ring

private theorem appendix_jet_window_norm (i : Fin 3) (a b w : ℝ) (hw : w ∈ Ioo 0 1)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (z : ℝ) :
    ‖realAppendixKernel ⟨i.val,by omega⟩ a b w u z‖ ≤ 4*gaussianJetEnvelope |a| z := by
  rw [realAppendixKernel_jet_eq_saddle i _ _ _ _ _ hu.1,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) hu.1)]
  have hs : u^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]⟩
  exact (mul_le_mul_of_nonneg_left (saddleLossKernel_norm_le i hw hs le_rfl)
      (mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) hu.1)).trans
    (mul_le_mul_of_nonneg_right (by linarith [hu.2])
      ((norm_nonneg (saddleLossKernel i a b w (u^2,z))).trans (saddleLossKernel_norm_le i hw hs le_rfl)))

def gapWeightWindow : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))

def gapWeightRectangle (Z : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) Z))

private theorem gapWeightWindow_first :
    ∀ᵐ p ∂gapWeightWindow, p.1 ∈ Ioc (0:ℝ) 1 := by
  have h : ∀ᵐ p ∂gapWeightWindow, p ∈ (Ioc (0:ℝ) 1) ×ˢ (univ : Set ℝ) := by
    unfold gapWeightWindow
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod MeasurableSet.univ)).2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
    exact Eventually.of_forall fun y ↦ ⟨hx,mem_univ y⟩
  exact h.mono fun _ hp ↦ hp.1

private theorem gapWeightRectangle_mem (Z : ℝ) :
    ∀ᵐ p ∂gapWeightRectangle Z, p.1 ∈ Ioc (0:ℝ) 1 ∧ p.2 ∈ Ioc (0:ℝ) Z := by
  change ∀ᵐ p ∂gapWeightRectangle Z, p ∈ (Ioc (0:ℝ) 1) ×ˢ (Ioc (0:ℝ) Z)
  unfold gapWeightRectangle
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)).2
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with y hy
  exact ⟨hx,hy⟩

private theorem gapWeightRectangle_le (Z : ℝ) :
    gapWeightRectangle Z ≤ gapWeightWindow := by
  unfold gapWeightRectangle gapWeightWindow
  rw [Measure.prod_restrict,Measure.prod_restrict]
  exact Measure.restrict_mono (Set.prod_mono Subset.rfl Ioc_subset_Ioi_self) le_rfl

private theorem gapWeightWindow_integrable_appendix (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Integrable (fun p : ℝ × ℝ ↦ realAppendixKernel 0 a b w p.1 p.2) gapWeightWindow := by
  have h₀ : Integrable (fun _ : ℝ ↦ (1:ℝ)) (volume.restrict (Ioc (0:ℝ) 1)) := integrable_const _
  have h₁ : Integrable (fun z ↦ 4*gaussianJetEnvelope |a| z)
      (volume.restrict (Ioi (0:ℝ))) :=
    ((gaussianJetEnvelope_integrable (abs_nonneg a)).const_mul 4).restrict
  have h₂ := h₀.mul_prod h₁
  apply h₂.mono' (continuous_realAppendixKernel 0 a b w hw).aestronglyMeasurable
  filter_upwards [gapWeightWindow_first] with p hp
  simpa using appendix_jet_window_norm 0 a b w hw p.1 ⟨hp.1.le,hp.2⟩ p.2

theorem gapWeightWindow_integrable (b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Integrable (fun p : ℝ × ℝ ↦ gapWeightKernel b w p.1 p.2) gapWeightWindow := by
  exact (gapWeightWindow_integrable_appendix b b w hw).sub
    (gapWeightWindow_integrable_appendix 0 b w hw)

theorem gapWeightWindow_integral (b w : ℝ) (hw : w ∈ Ioo 0 1) :
    (∫ p, gapWeightKernel b w p.1 p.2 ∂gapWeightWindow) = J b b w - J 0 b w := by
  have h (a : ℝ) :
      (∫ p, realAppendixKernel 0 a b w p.1 p.2 ∂gapWeightWindow) = J a b w := by
    rw [← integratedSaddleJet_zero_eq_J a b w hw, integratedSaddleJet_appendix 0 a b w hw]
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_prod _ (gapWeightWindow_integrable_appendix a b w hw)
  rw [show (fun p : ℝ × ℝ ↦ gapWeightKernel b w p.1 p.2) =
      (fun p : ℝ × ℝ ↦ realAppendixKernel 0 b b w p.1 p.2 -
        realAppendixKernel 0 0 b w p.1 p.2) from rfl]
  rw [integral_sub (gapWeightWindow_integrable_appendix b b w hw)
    (gapWeightWindow_integrable_appendix 0 b w hw),h b,h 0]

/-- A nonnegative lower bound for minus the weight jet is needed only on the
chosen rectangle. Pointwise monotonicity on its complement discards that complement
without a numerical tail error or differentiation under the integral. -/
theorem gapWeight_secant_of_rect_lower {b l r Z : ℝ} (L : ℝ × ℝ → ℝ)
    (hl : l ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1) (hlr : l < r)
    (hL : Integrable L (gapWeightRectangle Z))
    (hbound : ∀ p ∈ (Ioc (0:ℝ) 1) ×ˢ (Ioc (0:ℝ) Z), ∀ w ∈ Ioo l r,
      L p ≤ -gapWeightJet b w p.1 p.2) :
    (J b b r - J 0 b r) - (J b b l - J 0 b l) ≤
      -(r-l)*(∫ p, L p ∂gapWeightRectangle Z) := by
  let D : ℝ × ℝ → ℝ := fun p ↦ gapWeightKernel b l p.1 p.2 - gapWeightKernel b r p.1 p.2
  have hD : Integrable D gapWeightWindow :=
    (gapWeightWindow_integrable b l hl).sub (gapWeightWindow_integrable b r hr)
  have hDL : ∀ᵐ p ∂gapWeightRectangle Z, (r-l)*L p ≤ D p := by
    filter_upwards [gapWeightRectangle_mem Z] with p hp
    have hf := gapWeightKernel_secant hp.1.1.le hl hr hlr
      (fun w hw ↦ by linarith only [hbound p hp w hw])
    dsimp [D]
    linarith only [hf, show -(r-l)*L p = -((r-l)*L p) by ring]
  have hD0 : 0 ≤ᵐ[gapWeightWindow] D := by
    filter_upwards [gapWeightWindow_first] with p hp
    have hf := gapWeightKernel_secant (b := b) (z := p.2) (M := 0) hp.1.le hl hr hlr (fun w hw ↦ by
      rw [neg_zero]
      exact gapWeightJet_nonpos hp.1.le ⟨hl.1.trans hw.1,hw.2.trans hr.2⟩)
    dsimp [D]
    linarith only [hf, mul_zero (-(r-l))]
  have h₁ := integral_mono_ae (hL.const_mul (r-l))
    (hD.mono_measure (gapWeightRectangle_le Z)) hDL
  rw [integral_const_mul] at h₁
  have h₂ := integral_mono_measure (gapWeightRectangle_le Z) hD0 hD
  have h₃ : (∫ p, D p ∂gapWeightWindow) = (J b b l - J 0 b l) - (J b b r - J 0 b r) := by
    unfold D
    rw [integral_sub (gapWeightWindow_integrable b l hl) (gapWeightWindow_integrable b r hr),
      gapWeightWindow_integral b l hl,gapWeightWindow_integral b r hr]
  linarith only [h₁.trans h₂,h₃, show -(r-l)*(∫ p, L p ∂gapWeightRectangle Z) =
    -((r-l)*(∫ p, L p ∂gapWeightRectangle Z)) by ring]

/-- Rectangular lower Darboux bounds on the nonnegative weight sensitivity
give a quantitative bound on the full risk gap with no truncation penalty. -/
theorem gapWeight_secant_of_darboux {b l r Z : ℝ} {n m : ℕ}
    (hl : l ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1) (hlr : l < r)
    (hZ : 0 ≤ Z) (hn : 0 < n) (hm : 0 < m) (L : ℕ → ℕ → ℝ)
    (hcell : ∀ j < n, ∀ k < m,
      ∀ u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)),
      ∀ z ∈ Icc (panelPoint 0 Z m k) (panelPoint 0 Z m (k+1)),
      ∀ w ∈ Ioo l r, L j k ≤ -gapWeightJet b w u z) :
    (J b b r - J 0 b r) - (J b b l - J 0 b l) ≤
      -(r-l)*(panelStep 0 1 n * panelStep 0 Z m) *
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, L j k := by
  let F : ℝ × ℝ → ℝ := fun p ↦ gapWeightKernel b r p.1 p.2 - gapWeightKernel b l p.1 p.2
  have hF : Integrable F gapWeightWindow :=
    (gapWeightWindow_integrable b r hr).sub (gapWeightWindow_integrable b l hl)
  have hC : Continuous F :=
    (shortGapKernel_continuous b r hr).sub (shortGapKernel_continuous b l hl)
  have hFR : Integrable F (gapWeightRectangle Z) :=
    hF.mono_measure (gapWeightRectangle_le Z)
  have hF0 : 0 ≤ᵐ[gapWeightWindow] (-F) := by
    filter_upwards [gapWeightWindow_first] with p hp
    have hf := gapWeightKernel_secant (b := b) (z := p.2) (M := 0)
      hp.1.le hl hr hlr (fun w hw ↦ by
        rw [neg_zero]
        exact gapWeightJet_nonpos hp.1.le ⟨hl.1.trans hw.1,hw.2.trans hr.2⟩)
    change 0 ≤ -(gapWeightKernel b r p.1 p.2 - gapWeightKernel b l p.1 p.2)
    linarith only [hf, mul_zero (-(r-l))]
  have hCut := integral_mono_measure (gapWeightRectangle_le Z) hF0 hF.neg
  have hCut' : (∫ p, F p ∂gapWeightWindow) ≤ ∫ p, F p ∂gapWeightRectangle Z := by
    change (∫ p, -F p ∂gapWeightRectangle Z) ≤ (∫ p, -F p ∂gapWeightWindow) at hCut
    rw [integral_neg,integral_neg] at hCut
    exact le_of_neg_le_neg hCut
  have hEq : (∫ p, F p ∂gapWeightWindow) =
      (J b b r - J 0 b r) - (J b b l - J 0 b l) := by
    unfold F
    rw [integral_sub (gapWeightWindow_integrable b r hr) (gapWeightWindow_integrable b l hl),
      gapWeightWindow_integral b r hr,gapWeightWindow_integral b l hl]
  have hEqR : (∫ p, F p ∂gapWeightRectangle Z) = ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..Z, F (u,z) := by
    unfold gapWeightRectangle at hFR ⊢
    rw [integral_prod _ hFR,intervalIntegral.integral_of_le zero_le_one]
    simp only [intervalIntegral.integral_of_le hZ]
  have hD := rectangle_integral_le_darboux zero_le_one hZ hn hm hC
    (fun j k ↦ -(r-l)*L j k) (fun j hj k hk u hu z hz ↦ by
      have hU : 0 ≤ u := le_trans (by
        unfold panelPoint panelStep
        positivity) hu.1
      exact gapWeightKernel_secant (b := b) (z := z) hU hl hr hlr
        (fun w hw ↦ by linarith only [hcell j hj k hk u hu z hz w hw]))
  rw [hEq,hEqR] at hCut'
  refine hCut'.trans ?_
  convert hD using 1
  simp_rw [←Finset.mul_sum]
  ring

#print axioms gapWeight_secant_of_darboux

#print axioms gapWeightWindow_integral
#print axioms gapWeight_secant_of_rect_lower

end
end MathProofs.SequentialRobustLearning
