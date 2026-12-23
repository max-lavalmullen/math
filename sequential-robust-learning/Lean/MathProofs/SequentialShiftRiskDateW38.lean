import MathProofs.SequentialShiftRiskCoreW38
open scoped Topology
open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 220000

def translatedRiskDateW38 (a b w s : ℝ) : ℝ :=
  ∫ z, phi z*(saddleRiskDiffW38 a b w s (z+a*Real.sqrt s))^2

theorem translatedRiskDate_eq_w38 (a b w s : ℝ) (hs : 0 ≤ s) (hw : w ∈ Ioo 0 1) :
    (∫ z, gaussianMarginal a s z*(saddleRiskDiffW38 a b w s z)^2) =
      translatedRiskDateW38 a b w s := by
  let t := a*Real.sqrt s
  let d := saddleRiskDiffW38 a b w s
  let f (z : ℝ) := phi (z-t)*(d z)^2
  let g (z : ℝ) := phi (z+t)*(d z)^2
  have hsMap : Continuous (fun z : ℝ ↦ (s,z)) := continuous_const.prodMk continuous_id
  have hD : Continuous d := by
    have hh := (continuous_saddleRiskDiff_w38 a b w hw).comp hsMap
    exact hh
  have hf : Integrable f := integrable_weighted_unit_sq (integrable_phi_shift t)
    (fun z ↦ (phi_pos _).le) hD.measurable
    (fun z ↦ saddleRiskDiff_sq_bound_w38 _ _ _ _ _ hw)
  have hg : Integrable g := integrable_weighted_unit_sq
    (by simpa only [sub_neg_eq_add] using integrable_phi_shift (-t))
    (fun z ↦ (phi_pos _).le) hD.measurable
    (fun z ↦ saddleRiskDiff_sq_bound_w38 _ _ _ _ _ hw)
  have hfg : (∫ z, g z) = ∫ z, f z := by
    rw [←integral_neg_eq_self g]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      dsimp [g,f,d]
      rw [show -z+t=-(z-t) by ring,phi_even,saddleRiskDiff_odd_w38,neg_sq]
  have hR : (∫ z, gaussianMarginal a s z*(d z)^2) = ∫ z, (f z+g z)/2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      change gaussianMarginal a s z*(d z)^2 = (f z+g z)/2
      rw [(gaussian_joint_oracle a s z hs).1]
      simp only [f,g,t,div_mul_eq_mul_div,add_mul]
  change _ = ∫ z, phi z*(d (z+t))^2
  rw [hR,integral_div,integral_add hf hg,hfg]
  have hT : (∫ z, f z) = ∫ z, phi z*(d (z+t))^2 := by
    rw [← integral_add_right_eq_self f t]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by dsimp [f]; rw [add_sub_cancel_right]
  rw [hT]
  exact (add_self_div_two _)

theorem continuous_translatedRiskDate_w38 (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (translatedRiskDateW38 a b w) := by
  have hD := continuous_saddleRiskDiff_w38 a b w hw
  have hp : Continuous phi := by unfold phi; fun_prop
  have htMap (t : ℝ) : Continuous (fun z : ℝ ↦ (t,z+a*Real.sqrt t)) :=
    continuous_const.prodMk (continuous_id.add continuous_const)
  have hzMap (z : ℝ) : Continuous (fun t : ℝ ↦ (t,z+a*Real.sqrt t)) :=
    continuous_id.prodMk (continuous_const.add (continuous_const.mul Real.continuous_sqrt))
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (bound:=phi)
  · exact Eventually.of_forall fun t ↦ (hp.mul
      ((hD.comp (htMap t)).pow 2)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun z ↦ by
      change ‖phi z*(saddleRiskDiffW38 a b w t (z+a*Real.sqrt t))^2‖ ≤ phi z
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (phi_pos _).le (sq_nonneg _))]
      simpa using mul_le_mul_of_nonneg_left (saddleRiskDiff_sq_bound_w38 _ _ _ _ _ hw) (phi_pos z).le
  · exact integrable_phi
  · exact Eventually.of_forall fun z ↦
      ((continuous_const.mul ((hD.comp (hzMap z)).pow 2))).continuousAt


end
end MathProofs.SequentialRobustLearning
