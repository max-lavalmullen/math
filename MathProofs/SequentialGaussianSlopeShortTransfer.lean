import MathProofs.SequentialGaussianFactoredSlopeTail
import MathProofs.SequentialGaussianQuadratureTransfer

open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1300000

private theorem slopeObservation_split {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : IntegrableOn f (Ioi 0)) :
    (∫ z in Ioi (0:ℝ), f z) = (∫ z in (0:ℝ)..c, f z) + ∫ z in Ioi (c:ℝ), f z := by
  have hs : Ioc (0:ℝ) c ∪ Ioi (c:ℝ) = Ioi 0 := by
    ext z
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hc.trans_lt h
    · intro h
      exact (le_or_gt z c).imp (fun hz ↦ ⟨h,hz⟩) id
  have hD : Disjoint (Ioc (0:ℝ) c) (Ioi c) :=
    Set.disjoint_left.mpr (fun x hx hy ↦ (not_lt_of_ge hx.2) hy)
  rw [intervalIntegral.integral_of_le hc]
  rw [← setIntegral_union hD measurableSet_Ioi
    (hf.mono_set (fun _ hx ↦ hx.1)) (hf.mono_set (fun _ hx ↦ hc.trans_lt hx)),hs]

private theorem slopeRectangle_tail {F : ℝ → ℝ → ℝ} {c C : ℝ} (hc : 0 ≤ c)
    (hf : ∀ u ∈ Icc (0:ℝ) 1, IntegrableOn (F u) (Ioi 0))
    (hi : IntervalIntegrable (fun u ↦ ∫ z in Ioi (0:ℝ), F u z) volume 0 1)
    (hk : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..c, F u z) volume 0 1)
    (hT : ∀ u ∈ Icc (0:ℝ) 1, |∫ z in Ioi (c:ℝ), F u z| ≤ C) :
    |(∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), F u z) -
      (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..c, F u z)| ≤ C := by
  rw [← intervalIntegral.integral_sub hi hk]
  have he : (∫ u in (0:ℝ)..1, (∫ z in Ioi (0:ℝ), F u z) -
      (∫ z in (0:ℝ)..c, F u z)) = ∫ u in (0:ℝ)..1, ∫ z in Ioi (c:ℝ), F u z := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    change (∫ z in Ioi (0:ℝ), F u z) - (∫ z in (0:ℝ)..c, F u z) =
      ∫ z in Ioi (c:ℝ), F u z
    rw [slopeObservation_split hc (hf u hu)]
    ring
  rw [he,←Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun u ↦ ∫ z in Ioi (c:ℝ), F u z) (C := C) (fun u hu ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      simpa only [Real.norm_eq_abs] using hT u ⟨hu.1.le,hu.2⟩)
  simpa using h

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

private theorem slope_full_time_continuous (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (G : ℝ → ℝ) (hG : Integrable G) (hB : ∀ u ∈ Icc (0:ℝ) 1, ∀ z, ‖F (u,z)‖ ≤ G z) :
    ContinuousOn (fun u ↦ ∫ z in Ioi (0:ℝ), F (u,z)) (Icc 0 1) := by
  intro u hu
  apply tendsto_integral_filter_of_dominated_convergence (bound := G)
  · exact Eventually.of_forall fun u ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact Eventually.of_forall (hB v hv)
  · exact hG.restrict
  · exact Eventually.of_forall fun z ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousWithinAt


theorem gaussianSlope_short_rectangle_error {b w : ℝ} (hb : b ∈ Icc 0 (9/4))
    (hw : w ∈ Ioo 0 1) (hw₀ : 10/21 ≤ w) :
    |integratedSaddleJet 1 b b w -
      (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, realAppendixKernel 1 b b w u z)| ≤ (6:ℝ)/10^8 := by
  let F := fun u z ↦ realAppendixKernel 1 b b w u z
  have h₁ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (z : ℝ) : ‖F u z‖ ≤ 4*gaussianJetEnvelope |b| z :=
    appendix_jet_window_norm 1 b b w hw u hu z
  let G := fun z ↦ 4*gaussianJetEnvelope |b| z
  have hG : Integrable G := (gaussianJetEnvelope_integrable (abs_nonneg b)).const_mul 4
  have hC := continuous_realAppendixKernel 1 b b w hw
  have hI (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : IntegrableOn (F u) (Ioi 0) :=
    hG.restrict.mono' ((hC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall (h₁ u hu))
  have hT : IntervalIntegrable (fun u ↦ ∫ z in Ioi (0:ℝ), F u z) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (slope_full_time_continuous _ hC G hG h₁)
  have hR : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..6, F u z) volume 0 1 :=
    intervalIntegrable_iterated_of_continuous (f := fun p : ℝ × ℝ ↦ F p.1 p.2)
      (a := 0) (b := 1) (c := 0) (d := 6) zero_le_one (by norm_num) hC
  have hFull : (∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), F u z) = integratedSaddleJet 1 b b w := by
    rw [integratedSaddleJet_appendix _ _ _ _ hw]
    rfl
  rw [← hFull]
  exact slopeRectangle_tail (by norm_num : (0:ℝ) ≤ 6) hI hT hR
    (fun u hu ↦ (factoredSlope_short_tail hb hw hw₀ hu).le)

#print axioms gaussianSlope_short_rectangle_error
end
end MathProofs.SequentialRobustLearning
