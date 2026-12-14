import MathProofs.SequentialGaussianVariableTail
import MathProofs.SequentialAppendixRectangle
import MathProofs.SequentialGaussianStateTruncation

/-! Transfer a shorter rectangle to the full Gaussian risk jets using the
proved variable observation tail bound. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1700000

private theorem variableObservation_split {f : ℝ → ℝ} {Z : ℝ} (hZ : 0 ≤ Z) (hf : IntegrableOn f (Ioi 0)) :
    (∫ z in Ioi (0:ℝ), f z) = (∫ z in (0:ℝ)..Z, f z) + ∫ z in Ioi (Z:ℝ), f z := by
  have hs : Ioc (0:ℝ) Z ∪ Ioi (Z:ℝ) = Ioi 0 := by
    ext z
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      exact (le_or_gt z Z).imp (fun hz ↦ ⟨h,hz⟩) id
  have hD : Disjoint (Ioc (0:ℝ) Z) (Ioi Z) :=
    Set.disjoint_left.mpr (fun x hx hy ↦ (not_lt_of_ge hx.2) hy)
  rw [intervalIntegral.integral_of_le hZ]
  rw [← setIntegral_union hD measurableSet_Ioi
    (hf.mono_set (fun _ hx ↦ hx.1)) (hf.mono_set (fun _ hx ↦ hZ.trans_lt hx)),hs]

private theorem variableRectangle_tail {F : ℝ → ℝ → ℝ} {C Z : ℝ} (hZ : 0 ≤ Z)
    (hf : ∀ u ∈ Icc (0:ℝ) 1, IntegrableOn (F u) (Ioi 0))
    (hi : IntervalIntegrable (fun u ↦ ∫ z in Ioi (0:ℝ), F u z) volume 0 1)
    (hk : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..Z, F u z) volume 0 1)
    (hT : ∀ u ∈ Icc (0:ℝ) 1, |∫ z in Ioi (Z:ℝ), F u z| ≤ C) :
    |(∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), F u z) -
      (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..Z, F u z)| ≤ C := by
  rw [← intervalIntegral.integral_sub hi hk]
  have he : (∫ u in (0:ℝ)..1, (∫ z in Ioi (0:ℝ), F u z) -
      (∫ z in (0:ℝ)..Z, F u z)) = ∫ u in (0:ℝ)..1, ∫ z in Ioi (Z:ℝ), F u z := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    change (∫ z in Ioi (0:ℝ), F u z) - (∫ z in (0:ℝ)..Z, F u z) =
      ∫ z in Ioi (Z:ℝ), F u z
    rw [variableObservation_split hZ (hf u hu)]
    ring
  rw [he,←Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun u ↦ ∫ z in Ioi (Z:ℝ), F u z) (C := C) (fun u hu ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      simpa only [Real.norm_eq_abs] using hT u ⟨hu.1.le,hu.2⟩)
  simpa using h

private theorem variable_rectangle_intervalIntegrable (i : Fin 4) (a b w Z : ℝ) (hZ : 0 ≤ Z) (hw : w ∈ Ioo 0 1) :
    IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..Z, realAppendixKernel i a b w u z) volume 0 1 := by
  have hc := continuous_realAppendixKernel i a b w hw
  exact intervalIntegrable_iterated_of_continuous
    (f := fun p : ℝ × ℝ ↦ realAppendixKernel i a b w p.1 p.2)
    (a := 0) (b := 1) (c := 0) (d := Z) zero_le_one hZ hc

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

private theorem appendix_full_time_continuous (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (G : ℝ → ℝ) (hG : Integrable G) (hB : ∀ u ∈ Icc (0:ℝ) 1, ∀ z, ‖F (u,z)‖ ≤ G z) :
    ContinuousOn (fun u ↦ ∫ z in Ioi (0:ℝ), F (u,z)) (Icc 0 1) := by
  intro u hu
  apply tendsto_integral_filter_of_dominated_convergence (bound := G)
  · exact Eventually.of_forall fun u ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact Eventually.of_forall (hB v hv)
  · exact hG.restrict
  · exact Eventually.of_forall fun z ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousWithinAt


theorem variable_jet_rectangle_error (i : Fin 3) {a b w A Z : ℝ}
    (hA : A ∈ Icc 0 6) (ha : |a| ≤ A) (hw : w ∈ Ioo 0 1) (hZ : A+6 ≤ Z) :
    |integratedSaddleJet i a b w -
      (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..Z, realAppendixKernel ⟨i.val,by omega⟩ a b w u z)| ≤ (4:ℝ)/10^5 := by
  let j : Fin 4 := ⟨i.val,by omega⟩
  let F := fun u z ↦ realAppendixKernel j a b w u z
  have hF := continuous_realAppendixKernel j a b w hw
  have hG := (gaussianJetEnvelope_integrable (abs_nonneg a)).const_mul 4
  have hZ0 : 0 ≤ Z := by linarith [hA.1]
  have hfull : (∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), F u z) = integratedSaddleJet i a b w := by
    rw [integratedSaddleJet_appendix _ _ _ _ hw]
    simp only [F,j,realAppendixKernel_jet_eq]
  have hcut := variableRectangle_tail (F := F) (C := (4:ℝ)/10^5) hZ0
    (fun u hu ↦ hG.restrict.mono' ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall (appendix_jet_window_norm i a b w hw u hu)))
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (appendix_full_time_continuous _ hF _ hG (appendix_jet_window_norm i a b w hw)))
    (variable_rectangle_intervalIntegrable j a b w Z hZ0 hw)
    (fun u hu ↦ (variable_jet_tail_integral i hA ha hw hu hZ).le)
  rw [hfull] at hcut
  exact hcut

#print axioms variable_jet_rectangle_error
end
end MathProofs.SequentialRobustLearning
