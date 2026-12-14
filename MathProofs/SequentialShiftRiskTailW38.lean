import MathProofs.SequentialGaussianShiftRiskW38

open scoped Topology
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1200000

theorem shiftedRiskKernel_integrable_w38 {a b w u : ℝ} (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    Integrable (shiftedRiskKernelW38 a b w u) := by
  have hC := (continuous_shiftedRiskKernel_w38 a b w hw).comp (by fun_prop : Continuous (fun z : ℝ ↦ (u,z)))
  apply (integrable_phi.const_mul 4).mono' hC.aestronglyMeasurable
  exact Eventually.of_forall fun z ↦ by
    change ‖shiftedRiskKernelW38 a b w u z‖ ≤ 4*phi z
    rw [Real.norm_eq_abs,abs_of_nonneg (shiftedRiskKernel_pointwise_w38 (a := a) (z := z) hw hu).1]
    exact (shiftedRiskKernel_pointwise_w38 hw hu).2

private theorem risk_envelope_integrable_w38 : Integrable (fun z : ℝ ↦ (4:ℝ)*phi z) :=
  Integrable.const_mul integrable_phi (4:ℝ)

private theorem shiftedRisk_set_bound_w38 {a b w u : ℝ} (S : Set ℝ)
    (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    (∫ z in S, shiftedRiskKernelW38 a b w u z) ≤ ∫ z in S, (4:ℝ)*phi z := by
  have hI : Integrable (shiftedRiskKernelW38 a b w u) (volume.restrict S) :=
    (shiftedRiskKernel_integrable_w38 hw hu).restrict
  have hJ : Integrable (fun z : ℝ ↦ (4:ℝ)*phi z) (volume.restrict S) :=
    risk_envelope_integrable_w38.restrict
  exact integral_mono hI hJ (fun z ↦ (shiftedRiskKernel_pointwise_w38 (a := a) (z := z) hw hu).2)

theorem shiftedRisk_short_tail_w38 {a b w u : ℝ} (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    (∫ z in Ioi (6:ℝ), shiftedRiskKernelW38 a b w u z) ≤ 2/10^8 := by
  have H := shiftedRisk_set_bound_w38 (a := a) (b := b) (Ioi (6:ℝ)) hw hu
  rw [integral_const_mul] at H
  calc
    _ ≤ _ := H
    _ ≤ 4*(phi 6/6) := mul_le_mul_of_nonneg_left (integral_phi_tail_tangent (by norm_num)) (by norm_num)
    _ ≤ 4*((3/8:ℝ)^18/6) := by gcongr; exact phi_at_gap_cutoff
    _ ≤ _ := by norm_num

theorem shiftedRisk_rectangle_upper_w38 {a b w C : ℝ} (hw : w ∈ Ioo 0 1)
    (h : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, shiftedRiskKernelW38 a b w u z) ≤ C) :
    J a b w ≤ C+2/10^8 := by
  rw [J_eq_shiftedRisk_w38 a b w hw]
  have hCommon (S : Set ℝ) : IntervalIntegrable
      (fun u ↦ ∫ z in S, shiftedRiskKernelW38 a b w u z) volume (0:ℝ) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    have hM : Measurable (fun u ↦ ∫ z in S, shiftedRiskKernelW38 a b w u z) :=
      (continuous_shiftedRiskKernel_w38 a b w hw).stronglyMeasurable.integral_prod_right'.measurable
    apply (integrable_const (4:ℝ)).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg
      (fun z ↦ (shiftedRiskKernel_pointwise_w38 (a := a) (z := z) hw hu').1))]
    have hh := shiftedRisk_set_bound_w38 (a := a) (b := b) S hw hu'
    refine hh.trans ?_
    rw [integral_const_mul]
    have hFS : (∫ z in S, phi z) ≤ 1 := calc
      _ ≤ ∫ z, phi z :=
        setIntegral_le_integral integrable_phi (Eventually.of_forall fun z ↦ (phi_pos z).le)
      _ = _ := integral_phi
    simpa using mul_le_mul_of_nonneg_left hFS (by norm_num : (0:ℝ) ≤ 4)
  have hI : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..6, shiftedRiskKernelW38 a b w u z) volume 0 1 := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 6)]
    exact hCommon _
  have hL := hCommon (Ioi (0:ℝ))
  calc
    _ ≤ ∫ u in (0:ℝ)..1, (∫ z in (0:ℝ)..6, shiftedRiskKernelW38 a b w u z) + 2/10^8 := by
      apply intervalIntegral.integral_mono_on zero_le_one hL (hI.add intervalIntegrable_const)
      intro u hu
      have hf := shiftedRiskKernel_integrable_w38 (a := a) (b := b) hw hu
      have hsplit : (∫ z in Ioi (0:ℝ), shiftedRiskKernelW38 a b w u z) =
          (∫ z in Ioc (0:ℝ) 6, shiftedRiskKernelW38 a b w u z) +
            ∫ z in Ioi (6:ℝ), shiftedRiskKernelW38 a b w u z := by
        rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf.integrableOn hf.integrableOn,
          Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 6)]
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 6),hsplit]
      exact add_le_add_left (shiftedRisk_short_tail_w38 hw hu) _
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hI intervalIntegrable_const]
      simpa using add_le_add_right h ((2:ℝ)/10^8)

#print axioms shiftedRisk_rectangle_upper_w38
end
end MathProofs.SequentialRobustLearning
