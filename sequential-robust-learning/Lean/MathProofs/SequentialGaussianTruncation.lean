import MathProofs.SequentialGaussianAppendixTail

/-! Apply the exact analytic tail envelope to the risk and derivative
kernels used in numerical verification, with no Gaussian asymptotics. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

private theorem shifted_exp_tail (d r C : ℝ) (hr : r < 0) :
    IntegrableOn (fun t : ℝ ↦ C*Real.exp (r*(t-d))) (Ioi d) ∧
    (∫ t in Ioi d, C*Real.exp (r*(t-d))) = C/(-r) := by
  have H : (fun t : ℝ ↦ C*Real.exp (r*(t-d))) =
      (fun t ↦ (C*Real.exp (-r*d))*Real.exp (r*t)) := by
    funext t
    rw [show r*(t-d) = -r*d+r*t by ring,Real.exp_add]
    ring
  rw [H]
  refine ⟨(integrableOn_exp_mul_Ioi hr d).const_mul _,?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi hr d,show -r*d = -(r*d) by ring,Real.exp_neg]
  calc
    _ = (C/(-r))*((Real.exp (r*d))⁻¹ * Real.exp (r*d)) := by simp only [div_eq_mul_inv,inv_neg]; ring
    _ = _ := by rw [inv_mul_cancel₀ (Real.exp_pos (r*d)).ne',mul_one]

theorem appendix_abs_tail_of_bound {F : ℝ → ℝ} (hF : Measurable F)
    (hb : ∀ z ≥ 14, |F z| ≤ 40*(z+11/2)^2*phi (z-11/2)) :
    |∫ z in Ioi (14:ℝ), F z| < (2:ℝ)/10^12 := by
  let C : ℝ := 40*(39/2)^2*phi (17/2)
  let G : ℝ → ℝ := fun z ↦ C*Real.exp (-(13/2)*(z-14))
  have hG := shifted_exp_tail 14 (-(13/2)) C (by norm_num)
  have hM (z : ℝ) (hz : 14 < z) : |F z| ≤ G z := by
    refine (hb z hz.le).trans ?_
    have h := appendix_tail_envelope_pointwise (t := z-11/2) (by linarith)
    dsimp [G,C]
    rw [show z-11/2+11 = z+11/2 by ring,show z-11/2-17/2 = z-14 by ring] at h
    exact h
  have hi : IntegrableOn F (Ioi (14:ℝ)) := by
    apply hG.1.mono' hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    simpa only [Real.norm_eq_abs] using hM z hz
  calc
    _ ≤ (∫ z in Ioi (14:ℝ), |F z|) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioi (14:ℝ))) F
    _ ≤ (∫ z in Ioi (14:ℝ), G z) := setIntegral_mono_on hi.abs hG.1 measurableSet_Ioi hM
    _ = C/(13/2) := by simpa [G] using hG.2
    _ ≤ (40:ℝ)*(39/2)^2*(3/8)^36/(13/2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left appendix_phi_at_cutoff_bound
        (by norm_num)) (by norm_num)
    _ < _ := by norm_num

theorem appendix_jet_tail_integral (i : Fin 3) {a b w u : ℝ}
    (ha : |a| ≤ (11:ℝ)/2) (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    |∫ z in Ioi (14:ℝ), 2*u*positiveLossJet i a b w u z| < (2:ℝ)/10^12 := by
  apply appendix_abs_tail_of_bound _ (fun _ hz ↦ appendix_jet_tail_pointwise i ha hw hu hz)
  have h := (measurable_saddleLossKernel i a b w hw).comp (measurable_const.prodMk measurable_id :
    Measurable (fun z : ℝ ↦ (u^2,z)))
  have hm : Measurable (fun z ↦ (4*u)*saddleLossKernel i a b w (u^2,z)) := measurable_const.mul h
  convert hm using 1
  funext z
  symm
  show (4*u)*saddleLossKernel i a b w (u^2,z) = _
  simp only [saddleLossKernel,positiveLossJet,Real.sqrt_sq hu.1]
  split_ifs <;> ring

#print axioms appendix_jet_tail_integral
end
end MathProofs.SequentialRobustLearning
