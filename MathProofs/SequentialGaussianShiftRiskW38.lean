import MathProofs.SequentialShiftRiskDateW38
open scoped Topology
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1900000

def shiftedRiskKernelW38 (a b w u z : ℝ) : ℝ :=
  (2*u)*phi z*((saddleRiskDiffW38 a b w (u^2) (z+a*u))^2+
    (saddleRiskDiffW38 a b w (u^2) (-z+a*u))^2)

theorem continuous_shiftedRiskKernel_w38 (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ ↦ shiftedRiskKernelW38 a b w p.1 p.2) := by
  have hp : Continuous phi := by unfold phi; fun_prop
  have hD := continuous_saddleRiskDiff_w38 a b w hw
  unfold shiftedRiskKernelW38
  exact ((by fun_prop : Continuous (fun p : ℝ×ℝ ↦ 2*p.1)).mul (hp.comp continuous_snd)).mul
    (((hD.comp (by fun_prop : Continuous (fun p : ℝ×ℝ ↦ (p.1^2,p.2+a*p.1)))).pow 2).add
      ((hD.comp (by fun_prop : Continuous (fun p : ℝ×ℝ ↦ (p.1^2,-p.2+a*p.1)))).pow 2))

private theorem shiftRisk_fold_positive_w38 {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ z, f z) = ∫ z in Ioi (0:ℝ), f z+f (-z) := by
  have hneg := integral_comp_neg_Ioi (0:ℝ) f
  rw [neg_zero] at hneg
  have hfneg : Integrable (fun z ↦ f (-z)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [integral_add hf.integrableOn hfneg.integrableOn,hneg,←compl_Ioi]
  exact (integral_add_compl measurableSet_Ioi hf).symm

theorem J_eq_shiftedRisk_w38 (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    J a b w = ∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), shiftedRiskKernelW38 a b w u z := by
  have H : J a b w = ∫ s in (0:ℝ)..1, translatedRiskDateW38 a b w s := by
    unfold J gaussianRisk
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact translatedRiskDate_eq_w38 a b w s hs.1 hw
  rw [H,integral_window_sqrt_substitution (continuous_translatedRiskDate_w38 a b w hw).continuousOn]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  change (2*u)*translatedRiskDateW38 a b w (u^2) = _
  let d (z : ℝ) := saddleRiskDiffW38 a b w (u^2) (z+a*u)
  let f (z : ℝ) := phi z*(d z)^2
  have hMap : Continuous (fun z : ℝ ↦ (u^2,z+a*u)) :=
    continuous_const.prodMk (continuous_id.add continuous_const)
  have hd : Continuous d := by
    have hh := (continuous_saddleRiskDiff_w38 a b w hw).comp hMap
    exact hh
  have hf : Integrable f := integrable_weighted_unit_sq integrable_phi
    (fun z ↦ (phi_pos _).le) hd.measurable
    (fun z ↦ saddleRiskDiff_sq_bound_w38 _ _ _ _ _ hw)
  unfold translatedRiskDateW38
  rw [Real.sqrt_sq hu.1]
  change (2*u)*(∫ z, f z) = _
  rw [shiftRisk_fold_positive_w38 hf,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by dsimp [shiftedRiskKernelW38,f,d]; rw [phi_even]; ring

theorem shiftedRiskKernel_pointwise_w38 {a b w u z : ℝ} (hw : w ∈ Ioo 0 1)
    (hu : u ∈ Icc (0:ℝ) 1) : shiftedRiskKernelW38 a b w u z ∈ Icc 0 (4*phi z) := by
  unfold shiftedRiskKernelW38
  have hs := add_le_add
    (saddleRiskDiff_sq_bound_w38 a b w (u^2) (z+a*u) hw)
    (saddleRiskDiff_sq_bound_w38 a b w (u^2) (-z+a*u) hw)
  constructor
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu.1) (phi_pos _).le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · have hcoef : (2*u)*phi z ≤ 2*phi z :=
      mul_le_mul_of_nonneg_right (by linarith [hu.2]) (phi_pos z).le
    have H := mul_le_mul hcoef hs (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by norm_num) (phi_pos z).le)
    convert H using 1 <;> ring

#print axioms J_eq_shiftedRisk_w38
#print axioms shiftedRiskKernel_pointwise_w38
end
end MathProofs.SequentialRobustLearning
