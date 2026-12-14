import MathProofs.SequentialGaussianStateAppendix
import MathProofs.SequentialGaussianFactoredGapTail
import MathProofs.SequentialDarbouxBoxes

/-! Translate the positive-state error first and only then fold the
observation integral. Its omitted tails are independent of the strength. -/
open scoped Topology
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 900000

def shiftStateKernel (a b w u z : ℝ) : ℝ :=
  (2*u)*phi z*((1/2-saddleForecast b w (u^2) (z+a*u))^2 +
    (1/2-saddleForecast b w (u^2) (-z+a*u))^2)

theorem continuous_shiftStateKernel (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ shiftStateKernel a b w p.1 p.2) := by
  have hP : Continuous phi := by unfold phi; fun_prop
  have hD := continuous_saddleForecast b w hw
  unfold shiftStateKernel
  exact ((by fun_prop : Continuous (fun p : ℝ×ℝ ↦ 2*p.1)).mul (hP.comp continuous_snd)).mul
    (((continuous_const.sub (hD.comp (by fun_prop : Continuous (fun p : ℝ×ℝ ↦ (p.1^2,p.2+a*p.1))))).pow 2).add
    ((continuous_const.sub (hD.comp (by fun_prop : Continuous (fun p : ℝ×ℝ ↦ (p.1^2,-p.2+a*p.1))))).pow 2))

private theorem fold_positive {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ z, f z) = ∫ z in Ioi (0:ℝ), f z+f (-z) := by
  have hneg := integral_comp_neg_Ioi (0:ℝ) f
  rw [neg_zero] at hneg
  have hfneg : Integrable (fun z ↦ f (-z)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [integral_add hf.integrableOn hfneg.integrableOn,hneg,
    ←compl_Ioi]
  exact (integral_add_compl measurableSet_Ioi hf).symm

private theorem continuous_saddle_row (b w u : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (saddleForecast b w (u^2)) := by
  unfold saddleForecast
  refine Continuous.div (by fun_prop) (by fun_prop) (fun z ↦ ?_)
  have he : 0 ≤ (1-w)/w*Real.exp (b^2*(u^2)/2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  linarith [Real.cosh_pos (b*Real.sqrt (u^2)*z)]

theorem saddleStateError_shift_fold (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    saddleStateError a b w = ∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), shiftStateKernel a b w u z := by
  rw [saddleStateError,integral_window_sqrt_substitution (saddleStateErrorDate_continuous a b w hw).continuousOn]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  change (2*u)*saddleStateErrorDate a b w (u^2) = _
  let d (z : ℝ) := saddleForecast b w (u^2) (z+a*u)
  have hd : Continuous d := (continuous_saddle_row b w u hw).comp (by fun_prop : Continuous (fun z : ℝ ↦ z+a*u))
  let f (z : ℝ) := phi z*(1/2-d z)^2
  have hf : Integrable f := integrable_weighted_unit_sq integrable_phi
    (fun z ↦ (phi_pos z).le) (measurable_const.sub hd.measurable)
    (fun z ↦ square_sub_le_one_of_half (saddleForecast_bounded b w (u^2) (z+a*u) hw)
      (p := (1:ℝ)/2) (by norm_num))
  unfold saddleStateErrorDate
  rw [Real.sqrt_sq hu.1]
  change (2*u)*(∫ z, f z) = _
  rw [fold_positive hf,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by dsimp [shiftStateKernel,f,d]; rw [phi_even]; ring

theorem shiftStateKernel_pointwise {a b w u z : ℝ} (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    shiftStateKernel a b w u z ∈ Icc 0 (4*phi z) := by
  have hq (x : ℝ) := square_sub_le_one_of_half (saddleForecast_bounded b w (u^2) x hw)
    (p := (1:ℝ)/2) (by norm_num)
  unfold shiftStateKernel
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu.1) (phi_pos _).le)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)),?_⟩
  have hU := mul_le_mul (show 2*u ≤ 2 by linarith [hu.2])
    (show (1/2-saddleForecast b w (u^2) (z+a*u))^2 +
      (1/2-saddleForecast b w (u^2) (-z+a*u))^2 ≤ 2 by linarith [hq (z+a*u),hq (-z+a*u)])
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  have H := mul_le_mul_of_nonneg_right hU (phi_pos z).le
  convert H using 1 <;> ring

theorem shiftStateKernel_integrable {a b w u : ℝ} (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    Integrable (shiftStateKernel a b w u) := by
  have hC : Continuous (shiftStateKernel a b w u) := by
    have hF := continuous_saddle_row b w u hw
    have hP : Continuous phi := by unfold phi; fun_prop
    unfold shiftStateKernel
    exact (continuous_const.mul hP).mul (((continuous_const.sub (hF.comp (by fun_prop : Continuous (fun z : ℝ ↦ z+a*u)))).pow 2).add
      ((continuous_const.sub (hF.comp (by fun_prop : Continuous (fun z : ℝ ↦ -z+a*u)))).pow 2))
  apply (integrable_phi.const_mul 4).mono' hC.aestronglyMeasurable
  exact Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (shiftStateKernel_pointwise (a := a) (z := z) hw hu).1]
    exact (shiftStateKernel_pointwise hw hu).2

private theorem state_envelope_integrable : Integrable (fun z : ℝ ↦ (4:ℝ)*phi z) :=
  Integrable.const_mul integrable_phi (4:ℝ)

private theorem shiftState_set_bound {a b w u : ℝ} (S : Set ℝ)
    (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    (∫ z in S, shiftStateKernel a b w u z) ≤ ∫ z in S, (4:ℝ)*phi z := by
  have hI : Integrable (shiftStateKernel a b w u) (volume.restrict S) :=
    (shiftStateKernel_integrable hw hu).restrict
  have hJ : Integrable (fun z : ℝ ↦ (4:ℝ)*phi z) (volume.restrict S) :=
    state_envelope_integrable.restrict
  exact integral_mono hI hJ (fun z ↦ (shiftStateKernel_pointwise (a := a) (z := z) hw hu).2)

theorem shiftState_short_tail {a b w u : ℝ} (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    (∫ z in Ioi (6:ℝ), shiftStateKernel a b w u z) ≤ 2/10^8 := by
  have H := shiftState_set_bound (a := a) (b := b) (Ioi (6:ℝ)) hw hu
  rw [integral_const_mul] at H
  calc
    _ ≤ _ := H
    _ ≤ 4*(phi 6/6) := mul_le_mul_of_nonneg_left (integral_phi_tail_tangent (by norm_num)) (by norm_num)
    _ ≤ 4*((3/8:ℝ)^18/6) := by gcongr; exact phi_at_gap_cutoff
    _ ≤ _ := by norm_num

theorem shiftState_rectangle_upper {a b w C : ℝ} (hw : w ∈ Ioo 0 1)
    (h : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, shiftStateKernel a b w u z) ≤ C) :
    saddleStateError a b w ≤ C+2/10^8 := by
  rw [saddleStateError_shift_fold a b w hw]
  have hCommon (S : Set ℝ) : IntervalIntegrable
      (fun u ↦ ∫ z in S, shiftStateKernel a b w u z) volume (0:ℝ) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    have hM : Measurable (fun u ↦ ∫ z in S, shiftStateKernel a b w u z) :=
      (continuous_shiftStateKernel a b w hw).stronglyMeasurable.integral_prod_right'.measurable
    apply (integrable_const (4:ℝ)).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg
      (fun z ↦ (shiftStateKernel_pointwise (a := a) (z := z) hw hu').1))]
    have hh := shiftState_set_bound (a := a) (b := b) S hw hu'
    refine hh.trans ?_
    rw [integral_const_mul]
    have hFS : (∫ z in S, phi z) ≤ 1 := calc
      _ ≤ ∫ z, phi z :=
        setIntegral_le_integral integrable_phi (Eventually.of_forall fun z ↦ (phi_pos z).le)
      _ = _ := integral_phi
    simpa using mul_le_mul_of_nonneg_left hFS (by norm_num : (0:ℝ) ≤ 4)
  have hI : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..6, shiftStateKernel a b w u z) volume 0 1 := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 6)]
    exact hCommon _
  have hL := hCommon (Ioi (0:ℝ))
  calc
    _ ≤ ∫ u in (0:ℝ)..1, (∫ z in (0:ℝ)..6, shiftStateKernel a b w u z) + 2/10^8 := by
      apply intervalIntegral.integral_mono_on zero_le_one hL (hI.add intervalIntegrable_const)
      intro u hu
      have hf := shiftStateKernel_integrable (a := a) (b := b) hw hu
      have hsplit : (∫ z in Ioi (0:ℝ), shiftStateKernel a b w u z) =
          (∫ z in Ioc (0:ℝ) 6, shiftStateKernel a b w u z) +
            ∫ z in Ioi (6:ℝ), shiftStateKernel a b w u z := by
        rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf.integrableOn hf.integrableOn,
          Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 6)]
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 6),hsplit]
      exact add_le_add_left (shiftState_short_tail hw hu) _
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hI intervalIntegrable_const]
      simpa using add_le_add_right h ((2:ℝ)/10^8)

#print axioms saddleStateError_shift_fold
#print axioms shiftState_rectangle_upper
end
end MathProofs.SequentialRobustLearning
