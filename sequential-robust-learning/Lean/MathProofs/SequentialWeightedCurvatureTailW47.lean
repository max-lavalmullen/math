import MathProofs.SequentialFixedStateCurvatureTailW39
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Retaining the time weight before bounding the Gaussian tail lets the
analytic integration in time save a factor of five. -/
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1500000

theorem shiftedFixedFirst_time_weight_bound_w47 {a b w u z : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hz : 0 ≤ z) (hw : w ∈ Ioo 0 1) :
    |shiftedFixedStateFirstW39 a b w u z| ≤ (2*b*u^4)*(z*phi z) := by
  have hP := fixedStateWeight_bounds b w u (z+a*u) hb hu hw
  have hM := fixedStateWeight_bounds b w u (-z+a*u) hb hu hw
  have hD : |fixedStateWeight b w u (z+a*u)-fixedStateWeight b w u (-z+a*u)| ≤ 2*b*u^3 := by
    apply abs_le.mpr
    constructor
    · linarith only [hP.1,hM.2]
    · linarith only [hP.2,hM.1]
  have hZ : 0 ≤ z*phi z := mul_nonneg hz (phi_pos z).le
  unfold shiftedFixedStateFirstW39
  rw [abs_mul,show u*z*phi z = u*(z*phi z) by ring,abs_of_nonneg (mul_nonneg hu hZ)]
  exact (mul_le_mul_of_nonneg_left hD (mul_nonneg hu hZ)).trans_eq (by ring)

theorem shiftedFixedFirst_uniform_tail_w47 {a b w u c : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hc : 0 ≤ c) (hw : w ∈ Ioo 0 1) :
    |∫ z in Ioi c, shiftedFixedStateFirstW39 a b w u z| ≤ (2*b*u^4)*phi c := by
  obtain ⟨hI,hM⟩ := firstMoment_tail_w39 c hc
  have hB : ∀ᵐ z ∂volume.restrict (Ioi c),
      ‖shiftedFixedStateFirstW39 a b w u z‖ ≤ (2*b*u^4)*(z*phi z) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs]
    exact shiftedFixedFirst_time_weight_bound_w47 hb hu (hc.trans hz.le) hw
  have H := norm_integral_le_of_norm_le (hI.const_mul (2*b*u^4)) hB
  change ‖∫ z in Ioi c, shiftedFixedStateFirstW39 a b w u z‖ ≤
    (∫ z in Ioi c, (2*b*u^4)*(z*phi z)) at H
  rwa [Real.norm_eq_abs,integral_const_mul,hM] at H

theorem shiftedFixedFirst_weighted_interval_lower_w47 {a b w c L : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : w ∈ Ioo 0 1)
    (hL : L ≤ ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..c, shiftedFixedStateFirstW39 a b w u z) :
    L-(2*b*phi c)/5 ≤ fixedStateJetInt 1 a b w := by
  let f (u z : ℝ) := shiftedFixedStateFirstW39 a b w u z
  obtain ⟨hF,hM⟩ := firstMoment_tail_w39 0 le_rfl
  have hI (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      IntegrableOn (f u) (Ioi 0) := by
    have h := (continuous_shiftedFixedStateFirst_w39 a b w hw).comp
      (by fun_prop : Continuous (fun z : ℝ ↦ (u,z)))
    apply (hF.const_mul (2*b)).mono' h.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs]
    exact shiftedFixedStateFirst_bound_w39 hb hu hz.le hw
  have hconst (S : Set ℝ) (hS : S ⊆ Ioi 0) : IntervalIntegrable
      (fun u ↦ ∫ z in S, f u z) volume (0:ℝ) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    have hG : Measurable (fun u ↦ ∫ z in S, f u z) :=
      (continuous_shiftedFixedStateFirst_w39 a b w hw).stronglyMeasurable.integral_prod_right'.measurable
    apply (integrable_const (2*b*phi 0)).mono' hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
    have hF' : IntegrableOn (fun z ↦ (2*b)*(z*phi z)) (Ioi 0) := hF.const_mul (2*b)
    have hFI : IntegrableOn (fun z ↦ (2*b)*(z*phi z)) S := hF'.mono_set hS
    have hB : ∀ᵐ z ∂volume.restrict S, ‖f u z‖ ≤ (2*b)*(z*phi z) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hS (ae_restrict_mem (μ:=volume) measurableSet_Ioi)] with z hz
      rw [Real.norm_eq_abs]
      exact shiftedFixedStateFirst_bound_w39 hb ⟨hu.1.le,hu.2⟩ hz.le hw
    have H := norm_integral_le_of_norm_le hFI hB
    have K : (∫ z in S, (2*b)*(z*phi z)) ≤ (∫ z in Ioi (0:ℝ), (2*b)*(z*phi z)) := by
      apply setIntegral_mono_set hF'
      · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
        exact mul_nonneg (by positivity) (mul_nonneg hz.le (phi_pos _).le)
      · exact Eventually.of_forall fun z hz ↦ hS hz
    rw [show (∫ z in Ioi (0:ℝ), (2*b)*(z*phi z)) = 2*b*phi 0 by
      rw [integral_const_mul,hM]] at K
    exact H.trans K
  have hLeft : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..c, f u z) volume 0 1 := by
    simp_rw [intervalIntegral.integral_of_le hc]
    exact hconst _ (fun z hz ↦ hz.1)
  have hRight := hconst (Ioi 0) Subset.rfl
  have hWeight : Continuous (fun u : ℝ ↦ (2*b*phi c)*u^4) := by fun_prop
  have H : (∫ u in (0:ℝ)..1, (∫ z in (0:ℝ)..c, f u z)-(2*b*phi c)*u^4) ≤
      ∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), f u z := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (hLeft.sub (hWeight.intervalIntegrable _ _)) hRight
    intro u hu
    have hfi := hI u hu
    have hsplit : (∫ z in Ioi (0:ℝ), f u z) =
        (∫ z in Ioc (0:ℝ) c, f u z)+(∫ z in Ioi c, f u z) := by
      rw [←setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hfi.mono_set (fun z hz ↦ hz.1)) (hfi.mono_set (Ioi_subset_Ioi hc)),Ioc_union_Ioi_eq_Ioi hc]
    rw [intervalIntegral.integral_of_le hc,hsplit]
    have h := (abs_le.mp (shiftedFixedFirst_uniform_tail_w47 (a:=a) hb hu.1 hc hw)).1
    change -(2*b*u^4*phi c) ≤ ∫ z in Ioi c, f u z at h
    linarith only [show -(2*b*phi c*u^4) ≤ ∫ z in Ioi c, f u z by
      convert h using 1 <;> ring]
  rw [intervalIntegral.integral_sub hLeft (hWeight.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_pow] at H
  norm_num at H
  rw [shiftedFixedStateFirst_eq_w39 a b w hb hw,←intervalIntegral.integral_of_le zero_le_one]
  linarith only [H,hL]

#print axioms shiftedFixedFirst_weighted_interval_lower_w47
end
end MathProofs.SequentialRobustLearning
