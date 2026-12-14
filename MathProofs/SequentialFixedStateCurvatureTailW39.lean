import MathProofs.SequentialFixedStateCurvatureShiftW39

open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1400000

theorem shiftedFixedFirst_interval_lower_w39 {a b w C : ℝ} (hb : b ∈ Icc 0 (9/4))
    (hw : w ∈ Ioo 0 1)
    (hC : C ≤ ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, shiftedFixedStateFirstW39 a b w u z) :
    C-1/10^7 ≤ fixedStateJetInt 1 a b w := by
  let f (u z : ℝ) := shiftedFixedStateFirstW39 a b w u z
  obtain ⟨hF,hM⟩ := firstMoment_tail_w39 0 le_rfl
  have hI (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      IntegrableOn (f u) (Ioi 0) := by
    have h := (continuous_shiftedFixedStateFirst_w39 a b w hw).comp
      (by fun_prop : Continuous (fun z : ℝ ↦ (u,z)))
    apply (hF.const_mul (2*b)).mono' h.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs]
    exact shiftedFixedStateFirst_bound_w39 hb.1 hu (Set.mem_Ioi.mp hz).le hw
  have hconst (S : Set ℝ) (hS : S ⊆ Ioi 0) :
      IntervalIntegrable (fun u ↦ ∫ z in S, f u z) volume (0:ℝ) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    have hG : Measurable (fun u ↦ ∫ z in S, f u z) :=
      (continuous_shiftedFixedStateFirst_w39 a b w hw).stronglyMeasurable.integral_prod_right'.measurable
    apply (integrable_const (2*b*phi 0)).mono' hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioc] with u hu
    have hF' : IntegrableOn (fun z ↦ (2*b)*(z*phi z)) (Ioi 0) := hF.const_mul (2*b)
    have hFI : IntegrableOn (fun z ↦ (2*b)*(z*phi z)) S := hF'.mono_set hS
    have hB : ∀ᵐ z ∂volume.restrict S, ‖f u z‖ ≤ (2*b)*(z*phi z) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hS (ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi)] with z hz
      rw [Real.norm_eq_abs]
      exact shiftedFixedStateFirst_bound_w39 hb.1 ⟨hu.1.le,hu.2⟩ (Set.mem_Ioi.mp hz).le hw
    have H := norm_integral_le_of_norm_le hFI hB
    have K : (∫ z in S, (2*b)*(z*phi z)) ≤ (∫ z in Ioi (0:ℝ), (2*b)*(z*phi z)) := by
      apply setIntegral_mono_set hF'
      · filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with z hz
        exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb.1) (mul_nonneg (Set.mem_Ioi.mp hz).le (phi_pos _).le)
      · exact Eventually.of_forall fun z hz ↦ hS hz
    rw [show (∫ z in Ioi (0:ℝ), (2*b)*(z*phi z)) = 2*b*phi 0 by
      rw [integral_const_mul,hM]] at K
    exact H.trans K
  have hLeft : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..6, f u z) volume 0 1 := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 6)]
    exact hconst _ (fun z hz ↦ hz.1)
  have hRight := hconst (Ioi 0) Subset.rfl
  rw [shiftedFixedStateFirst_eq_w39 a b w hb.1 hw,←intervalIntegral.integral_of_le zero_le_one]
  calc
    C-1/10^7 ≤ (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, f u z)-1/10^7 := sub_le_sub_right hC _
    _ ≤ _ := by
      have H : (∫ u in (0:ℝ)..1, (∫ z in (0:ℝ)..6, f u z)-1/10^7) ≤
          ∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), f u z := by
        apply intervalIntegral.integral_mono_on zero_le_one (hLeft.sub intervalIntegrable_const) hRight
        intro u hu
        have hfi := hI u hu
        have hsplit : (∫ z in Ioi (0:ℝ), f u z) =
            (∫ z in Ioc (0:ℝ) 6, f u z)+(∫ z in Ioi (6:ℝ), f u z) := by
          rw [←setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
                (hfi.mono_set (fun z hz ↦ hz.1)) (hfi.mono_set (Ioi_subset_Ioi (by norm_num))),
            Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 6)]
        rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 6),hsplit]
        exact sub_le_iff_le_add.mpr (by
          have h := (abs_le.mp (shiftedFixedStateFirst_tail_w39 (a:=a) hb hu hw)).1
          change -(1/10^7:ℝ) ≤ ∫ z in Ioi (6:ℝ), f u z at h
          linarith only [h])
      rw [intervalIntegral.integral_sub hLeft intervalIntegrable_const] at H
      simpa using H

#print axioms shiftedFixedFirst_interval_lower_w39
end
end MathProofs.SequentialRobustLearning
