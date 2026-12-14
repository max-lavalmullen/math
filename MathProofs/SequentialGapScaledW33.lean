import MathProofs.SequentialGaussianGapWeightTransfer

open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1500000

def endpointGap (w s : ℝ) : ℝ :=
  ∫ z in Ioi (0:ℝ), gapWeightKernel s w 1 z

private theorem gapKernel_scale_time {b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    gapWeightKernel b w u z = u * gapWeightKernel (b*u) w 1 z := by
  rw [gapWeightKernel_eq_quotient hu hw, gapWeightKernel_eq_quotient zero_le_one hw]
  simp only [mul_one,one_mul]
  rw [show b^2*u^2 = (b*u)^2 by ring]
  ring

private theorem inner_scale {b w u : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    (∫ z in Ioi (0:ℝ), gapWeightKernel b w u z) = u * endpointGap w (b*u) := by
  unfold endpointGap
  rw [←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ gapKernel_scale_time hu hw)

private theorem gap_inner_intervalIntegrable (b w : ℝ) (hw : w ∈ Ioo 0 1) :
    IntervalIntegrable (fun u ↦ ∫ z in Ioi (0:ℝ), gapWeightKernel b w u z) volume 0 1 := by
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (gapWeightWindow_integrable b w hw).integral_prod_left

theorem gapScaled_intervalIntegrable {b w : ℝ} (hb : 0 < b) (hw : w ∈ Ioo 0 1) :
    IntervalIntegrable (fun s ↦ s * endpointGap w s) volume 0 b := by
  have hi := gap_inner_intervalIntegrable b w hw
  have hj : IntervalIntegrable (fun u ↦ u * endpointGap w (b*u)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
    apply hi.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with u hu
    exact inner_scale hu.1.le hw
  have hk : IntervalIntegrable (fun u ↦ (b*u) * endpointGap w (b*u)) volume 0 1 := by
    simpa only [mul_assoc] using hj.const_mul b
  apply (IntervalIntegrable.comp_mul_left_iff (f := fun s ↦ s * endpointGap w s)
    (a := 0) (b := b) hb.ne').mp
  simpa only [zero_div,div_self hb.ne'] using hk

theorem gapTimeScaling {b w : ℝ} (hb : 0 < b) (hw : w ∈ Ioo 0 1) :
    b^2 * (J b b w - J 0 b w) = ∫ s in (0:ℝ)..b, s * endpointGap w s := by
  have h := gapWeightWindow_integral b w hw
  rw [gapWeightWindow, integral_prod _ (gapWeightWindow_integrable b w hw),
    ← intervalIntegral.integral_of_le zero_le_one] at h
  rw [←h]
  have heq : (∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), gapWeightKernel b w u z) =
      ∫ u in (0:ℝ)..1, u * endpointGap w (b*u) :=
    intervalIntegral.integral_congr (fun u hu ↦ by
      rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hu
      exact inner_scale hu.1 hw)
  rw [heq]
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := (1:ℝ))
    (f := fun s ↦ s * endpointGap w s) b
  simpa only [mul_zero,mul_one,smul_eq_mul,pow_two,mul_assoc,intervalIntegral.integral_const_mul] using hs

theorem gapTimeScaling_transport {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw : w ∈ Ioo 0 1) :
    b^2 * (J b b w - J 0 b w) =
      a^2 * (J a a w - J 0 a w) + ∫ s in a..b, s * endpointGap w s := by
  have hA := gapScaled_intervalIntegrable ha hw
  have hB := gapScaled_intervalIntegrable (ha.trans_le hab) hw
  rw [gapTimeScaling (ha.trans_le hab) hw, gapTimeScaling ha hw]
  exact (intervalIntegral.integral_add_adjacent_intervals hA (hA.symm.trans hB)).symm

#print axioms gapTimeScaling_transport
end
end MathProofs.SequentialRobustLearning
