import MathProofs.SequentialAppendixRectangle
import MathProofs.SequentialGaussianStateTruncation

/-! The rigorous rectangle error plus the omitted observation tail bounds
the actual Gaussian risk jets and state error, not just truncated integrals. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1700000

private theorem appendixObservation_split {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    (∫ z in Ioi (0:ℝ), f z) = (∫ z in (0:ℝ)..14, f z) + ∫ z in Ioi (14:ℝ), f z := by
  have hs : Ioc (0:ℝ) 14 ∪ Ioi (14:ℝ) = Ioi 0 := by
    ext z
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      exact (le_or_gt z 14).imp (fun hz ↦ ⟨h,hz⟩) id
  have hD : Disjoint (Ioc (0:ℝ) 14) (Ioi 14) :=
    Set.disjoint_left.mpr (fun x hx hy ↦ (not_lt_of_ge hx.2) hy)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 14)]
  rw [← setIntegral_union hD measurableSet_Ioi
    (hf.mono_set (fun _ hx ↦ hx.1)) (hf.mono_set (fun _ hx ↦ (by norm_num : (0:ℝ) ≤ 14).trans_lt hx)),hs]

private theorem appendixRectangle_tail {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hf : ∀ u ∈ Icc (0:ℝ) 1, IntegrableOn (F u) (Ioi 0))
    (hi : IntervalIntegrable (fun u ↦ ∫ z in Ioi (0:ℝ), F u z) volume 0 1)
    (hk : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..14, F u z) volume 0 1)
    (hT : ∀ u ∈ Icc (0:ℝ) 1, |∫ z in Ioi (14:ℝ), F u z| ≤ C) :
    |(∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), F u z) -
      (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..14, F u z)| ≤ C := by
  rw [← intervalIntegral.integral_sub hi hk]
  have he : (∫ u in (0:ℝ)..1, (∫ z in Ioi (0:ℝ), F u z) -
      (∫ z in (0:ℝ)..14, F u z)) = ∫ u in (0:ℝ)..1, ∫ z in Ioi (14:ℝ), F u z := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    change (∫ z in Ioi (0:ℝ), F u z) - (∫ z in (0:ℝ)..14, F u z) =
      ∫ z in Ioi (14:ℝ), F u z
    rw [appendixObservation_split (hf u hu)]
    ring
  rw [he,←Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun u ↦ ∫ z in Ioi (14:ℝ), F u z) (C := C) (fun u hu ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      simpa only [Real.norm_eq_abs] using hT u ⟨hu.1.le,hu.2⟩)
  simpa using h

private theorem appendix_rectangle_intervalIntegrable (i : Fin 4) (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..14, realAppendixKernel i a b w u z) volume 0 1 := by
  have hc := continuous_realAppendixKernel i a b w hw
  exact intervalIntegrable_iterated_of_continuous
    (f := fun p : ℝ × ℝ ↦ realAppendixKernel i a b w p.1 p.2)
    (a := 0) (b := 1) (c := 0) (d := 14) zero_le_one (by norm_num) hc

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

theorem appendix_jet_full_error (i : Fin 3) {a b w : ℝ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    |integratedSaddleJet i a b w - appendixRectRule ⟨i.val,by omega⟩ a b w| ≤
      (14:ℝ)*appendixKernelModulus ⟨i.val,by omega⟩/10^13 + (2:ℝ)/10^12 := by
  let j : Fin 4 := ⟨i.val,by omega⟩
  let F := fun u z ↦ realAppendixKernel j a b w u z
  have hF := continuous_realAppendixKernel j a b w hw
  have hG := (gaussianJetEnvelope_integrable (abs_nonneg a)).const_mul 4
  have hfull : (∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), F u z) = integratedSaddleJet i a b w := by
    rw [integratedSaddleJet_appendix _ _ _ _ hw]
    simp only [F,j,realAppendixKernel_jet_eq]
  have hcut := appendixRectangle_tail (F := F) (C := (2:ℝ)/10^12)
    (fun u hu ↦ hG.restrict.mono' ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall (appendix_jet_window_norm i a b w hw u hu)))
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (appendix_full_time_continuous _ hF _ hG (appendix_jet_window_norm i a b w hw)))
    (appendix_rectangle_intervalIntegrable j a b w hw)
    (fun u hu ↦ by simpa only [F,j,realAppendixKernel_jet_eq] using (appendix_jet_tail_integral i ha hw hu).le)
  rw [hfull] at hcut
  have hQ := appendixRectRule_error j ha hb hw
  let R := ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..14, F u z
  calc
    _ ≤ |integratedSaddleJet i a b w - R| + |R - appendixRectRule j a b w| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hcut hQ).trans_eq (add_comm _ _)

private theorem realAppendixKernel_state_eq (a b w u z : ℝ) :
    realAppendixKernel 3 a b w u z = appendixStateKernel a b w u z := by
  norm_num [realAppendixKernel]

private theorem appendixStateKernel_eq_joint (a b w u z : ℝ) (hu : 0 ≤ u) :
    appendixStateKernel a b w u z = (4*u)*jointSaddleStateErrorKernel a b w (u^2) z := by
  unfold appendixStateKernel jointSaddleStateErrorKernel
  rw [Real.sqrt_sq hu]
  ring

theorem appendix_state_full_error {a b w : ℝ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    |saddleStateError a b w - appendixRectRule 3 a b w| ≤
      (14:ℝ)*appendixKernelModulus 3/10^13 + (2:ℝ)/10^12 := by
  let F := fun u z ↦ realAppendixKernel 3 a b w u z
  have hEq (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      (∫ z in Ioi (0:ℝ), F u z) = (2*u)*saddleStateErrorDate a b w (u^2) := by
    rw [saddleStateErrorDate_eq_joint _ _ _ _ hw]
    change _ = (2*u)*∫ z, jointSaddleStateErrorKernel a b w (u^2) z
    rw [integral_even_eq_two_pos (jointSaddleStateErrorKernel_integrable a b w _ hw)
      (jointSaddleStateErrorKernel_even a b w _),←mul_assoc,←integral_const_mul]
    rw [show (2:ℝ)*u*2 = 4*u by ring]
    simp_rw [F,realAppendixKernel_state_eq,appendixStateKernel_eq_joint a b w u _ hu.1]
  have hG : Continuous (fun u : ℝ ↦ (2*u)*saddleStateErrorDate a b w (u^2)) :=
    (continuous_const.mul continuous_id).mul ((saddleStateErrorDate_continuous a b w hw).comp (continuous_id.pow 2))
  have hI : IntervalIntegrable (fun u ↦ ∫ z in Ioi (0:ℝ), F u z) volume 0 1 := by
    refine (hG.intervalIntegrable 0 1).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le zero_le_one] at hu
    exact (hEq u ⟨hu.1.le,hu.2⟩).symm
  have hfull : (∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), F u z) = saddleStateError a b w := by
    rw [saddleStateError_appendix _ _ _ hw]
    simp only [F,realAppendixKernel_state_eq]
  have hcut := appendixRectangle_tail (F := F) (C := (2:ℝ)/10^12)
    (fun u hu ↦ by
      simp_rw [F,realAppendixKernel_state_eq,appendixStateKernel_eq_joint a b w u _ hu.1]
      exact ((jointSaddleStateErrorKernel_integrable a b w _ hw).const_mul _).integrableOn)
    hI (appendix_rectangle_intervalIntegrable 3 a b w hw)
    (fun u hu ↦ by simpa only [F,realAppendixKernel_state_eq] using (appendix_state_tail_integral ha hw hu).le)
  rw [hfull] at hcut
  have hQ := appendixRectRule_error 3 ha hb hw
  let R := ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..14, F u z
  calc
    _ ≤ |saddleStateError a b w - R| + |R - appendixRectRule 3 a b w| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hcut hQ).trans_eq (add_comm _ _)

#print axioms appendix_state_full_error
#print axioms appendix_jet_full_error
end
end MathProofs.SequentialRobustLearning
