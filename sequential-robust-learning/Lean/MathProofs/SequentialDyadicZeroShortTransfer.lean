import MathProofs.SequentialDyadicZeroShortRect
import MathProofs.SequentialGaussianQuadratureTransfer

/-! One-sided transfer from the short rectangle to the physical zero-trial risk. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 600000

private theorem shortZeroObservation_split {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : IntegrableOn f (Ioi 0)) :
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
  have hl : IntegrableOn f (Ioc (0:ℝ) c) := hf.mono_set (fun _ hx ↦ hx.1)
  have hr : IntegrableOn f (Ioi c) := hf.mono_set (fun _ hx ↦ hc.trans_lt hx)
  calc
    _ = ∫ z in Ioc (0:ℝ) c ∪ Ioi c, f z := by rw [hs]
    _ = (∫ z in Ioc (0:ℝ) c, f z) + ∫ z in Ioi c, f z :=
      setIntegral_union hD measurableSet_Ioi hl hr
    _ = _ := by rw [intervalIntegral.integral_of_le hc]

private theorem shortZero_full_time_continuous (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (G : ℝ → ℝ) (hG : Integrable G) (hB : ∀ u ∈ Icc (0:ℝ) 1, ∀ z, ‖F (u,z)‖ ≤ G z) :
    ContinuousOn (fun u ↦ ∫ z in Ioi (0:ℝ), F (u,z)) (Icc 0 1) := by
  intro u hu
  apply tendsto_integral_filter_of_dominated_convergence (bound := G)
  · exact Eventually.of_forall fun u ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact Eventually.of_forall (hB v hv)
  · exact hG.restrict
  · exact Eventually.of_forall fun z ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousWithinAt



private theorem shortZero_tailTransfer {F : ℝ → ℝ → ℝ} {c C : ℝ} (hc : 0 ≤ c)
    (hf : ∀ u ∈ Icc (0:ℝ) 1, IntegrableOn (F u) (Ioi 0))
    (hi : IntervalIntegrable (fun u ↦ ∫ z in Ioi (0:ℝ), F u z) volume 0 1)
    (hk : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..c, F u z) volume 0 1)
    (hN : ∀ u ∈ Icc (0:ℝ) 1, ∀ z, 0 ≤ F u z)
    (hT : ∀ u ∈ Icc (0:ℝ) 1, |∫ z in Ioi c, F u z| ≤ C) :
    let D := (∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), F u z) -
      (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..c, F u z)
    0 ≤ D ∧ D ≤ C := by
  dsimp only
  rw [← intervalIntegral.integral_sub hi hk]
  have he : (∫ u in (0:ℝ)..1, (∫ z in Ioi (0:ℝ), F u z) -
      (∫ z in (0:ℝ)..c, F u z)) = ∫ u in (0:ℝ)..1, ∫ z in Ioi c, F u z := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    change (∫ z in Ioi (0:ℝ), F u z) - (∫ z in (0:ℝ)..c, F u z) =
      ∫ z in Ioi c, F u z
    rw [shortZeroObservation_split hc (hf u hu)]
    ring
  rw [he]
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro u hu
    exact integral_nonneg (hN u hu)
  · have ht := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (f := fun u ↦ ∫ z in Ioi c, F u z)
      (C := C) (fun u hu ↦ by
        rw [uIoc_of_le zero_le_one] at hu
        simpa only [Real.norm_eq_abs] using hT u ⟨hu.1.le,hu.2⟩)
    exact (le_abs_self _).trans (by simpa using ht)

private theorem shortZero_full_eq_J (b w : ℝ) (hw : w ∈ Ioo 0 1) :
    (∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), realAppendixKernel 0 0 b w u z) = J 0 b w := by
  rw [← integratedSaddleJet_zero_eq_J 0 b w hw, integratedSaddleJet_appendix 0 0 b w hw]
  rfl

theorem zeroRiskShortRule_full_enclosure {b w : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    zeroRiskShortRule b w - ((11/2:ℝ)*5)/10^13 ≤ J 0 b w ∧
      J 0 b w ≤ zeroRiskShortRule b w + ((11/2:ℝ)*5)/10^13 + (8:ℝ)/10^8 := by
  let F := fun u z ↦ realAppendixKernel 0 0 b w u z
  have hf := continuous_realAppendixKernel 0 0 b w hw
  have hN (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (z : ℝ) : 0 ≤ F u z :=
    (zeroRiskKernel_nonneg_le_phi (b := b) (z := z) hu hw).1
  have hm (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (z : ℝ) : ‖F u z‖ ≤ phi z := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hN u hu z)]
    exact (zeroRiskKernel_nonneg_le_phi (b := b) (z := z) hu hw).2
  have hI (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : IntegrableOn (F u) (Ioi 0) :=
    integrable_phi.integrableOn.mono' ((hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall (hm u hu))
  have hFull : (∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), F u z) = J 0 b w := shortZero_full_eq_J b w hw
  have hi : IntervalIntegrable (fun u ↦ ∫ z in Ioi (0:ℝ), F u z) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (shortZero_full_time_continuous _ hf _ integrable_phi hm)
  have hr : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..(11/2), F u z) volume 0 1 :=
    intervalIntegrable_iterated_of_continuous
      (f := fun p : ℝ × ℝ ↦ realAppendixKernel 0 0 b w p.1 p.2)
      (a := 0) (b := 1) (c := 0) (d := 11/2) zero_le_one (by norm_num) hf
  have ht := shortZero_tailTransfer (F := F) (C := (8:ℝ)/10^8)
    (by norm_num : (0:ℝ) ≤ 11/2) hI hi hr hN
    (fun u hu ↦ (zeroRiskKernel_short_tail (b := b) hu hw).le)
  rw [hFull] at ht
  have Hrect : |(∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..(11/2), F u z) - zeroRiskShortRule b w| ≤
      ((11/2:ℝ)*5)/10^13 := zeroRiskShortRule_rect_error hb hw
  have hRect := abs_le.mp Hrect
  exact ⟨by linarith only [hRect.1,ht.1],by linarith only [hRect.2,ht.2]⟩

#print axioms zeroRiskShortRule_full_enclosure
end
end MathProofs.SequentialRobustLearning
