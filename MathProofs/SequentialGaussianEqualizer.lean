import MathProofs.SequentialGaussianHalfLine

/-! Strict identification of the equalizing weight for the actual Gaussian risk. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1500000

theorem saddleForecast_between_oracles {b w v s z : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hz : 0 < z) (hw : w ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) (hwv : w < v) :
    0 < saddleForecast b w s z ∧ saddleForecast b w s z < saddleForecast b v s z ∧
      saddleForecast b v s z < oracleJet₀ (Real.sqrt s*z) b := by
  let x := b*Real.sqrt s*z
  let E := Real.exp (b^2*s/2)
  let C := Real.cosh x
  let S := Real.sinh x
  let D := fun r : ℝ ↦ 2*(C+(1-r)/r*E)
  have hE : 0 < E := Real.exp_pos _
  have hC : 0 < C := Real.cosh_pos _
  have hS : 0 < S := Real.sinh_pos_iff.mpr (mul_pos (mul_pos hb (Real.sqrt_pos.2 hs)) hz)
  have hD (r : ℝ) (hr : r ∈ Ioo 0 1) : 2*C < D r := by
    have hp := mul_pos (div_pos (sub_pos.mpr hr.2) hr.1) hE
    dsimp [D]; linarith
  have hW : 0 < D w := (by positivity : 0 < 2*C).trans (hD w hw)
  have hV : 0 < D v := (by positivity : 0 < 2*C).trans (hD v hv)
  have hDV : D v < D w := by
    have hR : (1-v)/v < (1-w)/w := by
      apply (div_lt_div_iff₀ hv.1 hw.1).mpr
      nlinarith only [hwv]
    have hRE := mul_lt_mul_of_pos_right hR hE
    dsimp [D]; linarith
  have hO : oracleJet₀ (Real.sqrt s*z) b = S/(2*C) := by
    unfold oracleJet₀
    rw [show Real.sqrt s*z*b = x by dsimp [x]; ring, Real.tanh_eq_sinh_div_cosh]
    dsimp [S,C]; ring
  rw [hO]
  change 0 < S/D w ∧ S/D w < S/D v ∧ S/D v < S/(2*C)
  exact ⟨div_pos hS hW,div_lt_div_of_pos_left hS hV hDV,
    div_lt_div_of_pos_left hS (by positivity) (hD v hv)⟩

private theorem gaussianRiskWindow_ne_zero : gaussianRiskWindow ≠ 0 := by
  intro h
  have hR := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1)) h
  simp [gaussianRiskWindow, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc] at hR

theorem gaussianRiskWindow_observation_ne_zero :
    ∀ᵐ p ∂gaussianRiskWindow, p.2 ≠ 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0} := by
    exact measurable_snd ((measurableSet_singleton (0:ℝ)).compl)
  rw [gaussianRiskWindow,Measure.ae_prod_iff_ae_ae hm]
  exact Eventually.of_forall fun _ ↦ by simpa [ae_iff] using
    (measure_singleton (0:ℝ) : (volume : Measure ℝ) ({0} : Set ℝ) = 0)

theorem window_integral_lt {f g : ℝ × ℝ → ℝ} (hf : Integrable f gaussianRiskWindow)
    (hg : Integrable g gaussianRiskWindow) (hlt : ∀ᵐ p ∂gaussianRiskWindow, f p < g p) :
    (∫ p, f p ∂gaussianRiskWindow) < ∫ p, g p ∂gaussianRiskWindow := by
  rw [← sub_pos, ← integral_sub hg hf]
  apply (integral_pos_iff_support_of_nonneg_ae
    (show 0 ≤ᵐ[gaussianRiskWindow] (fun p ↦ g p-f p) from hlt.mono fun _ h ↦ (sub_pos.mpr h).le)
    (hg.sub hf)).mpr
  have hs : Function.support (fun p ↦ g p-f p) =ᵐ[gaussianRiskWindow] (univ : Set (ℝ × ℝ)) :=
    hlt.mono fun p hp ↦ by
      apply propext
      change p ∈ Function.support (fun x ↦ g x-f x) ↔ p ∈ univ
      simp [Function.mem_support, (sub_pos.mpr hp).ne']
  rw [measure_congr hs, pos_iff_ne_zero]
  exact mt Measure.measure_univ_eq_zero.mp gaussianRiskWindow_ne_zero

private theorem contact_kernel_weight_comparison {b w v s z : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hz : 0 < z) (hw : w ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) (hwv : w < v) :
    saddleLossKernel 0 0 b w (s,z) < saddleLossKernel 0 0 b v (s,z) ∧
      saddleLossKernel 0 b b v (s,z) < saddleLossKernel 0 b b w (s,z) := by
  obtain ⟨h₁,h₂,h₃⟩ := saddleForecast_between_oracles hb hs hz hw hv hwv
  have hDiff : 0 < oracleJet₀ (Real.sqrt s*z) b - saddleForecast b v s z := sub_pos.2 h₃
  have hbpos (a : ℝ) : 0 < observationJet₀ (Real.sqrt s) a z := add_pos (phi_pos _) (phi_pos _)
  have hZ : oracleJet₀ (Real.sqrt s*z) 0 = 0 := by simp [oracleJet₀]
  simp only [saddleLossKernel,lossJet₀,hZ,zero_sub,neg_sq]
  constructor <;> apply div_lt_div_of_pos_right _ (by norm_num) <;>
    apply mul_lt_mul_of_pos_left _ (hbpos _)
  · exact pow_lt_pow_left₀ h₂ h₁.le (by decide)
  · exact pow_lt_pow_left₀ (sub_lt_sub_left h₂ _) hDiff.le (by decide)

theorem gaussian_contact_risks_strict_weight {b w v : ℝ} (hb : 0 < b)
    (hw : w ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) (hwv : w < v) :
    J 0 b w < J 0 b v ∧ J b b v < J b b w := by
  have hp : ∀ᵐ p ∂gaussianRiskWindow,
      saddleLossKernel 0 0 b w p < saddleLossKernel 0 0 b v p ∧
      saddleLossKernel 0 b b v p < saddleLossKernel 0 b b w p := by
    filter_upwards [gaussianRiskWindow_date,gaussianRiskWindow_observation_ne_zero] with ⟨s,z⟩ hs hz
    rcases lt_or_gt_of_ne hz with h | h
    · have H := contact_kernel_weight_comparison hb hs.1 (neg_pos.mpr h) hw hv hwv
      simpa only [saddleLossKernel_even] using H
    · exact contact_kernel_weight_comparison hb hs.1 h hw hv hwv
  simp only [← integratedSaddleJet_zero_eq_J _ _ _ hw, ← integratedSaddleJet_zero_eq_J _ _ _ hv,
    integratedSaddleJet]
  exact ⟨window_integral_lt (integrable_saddleLossKernel 0 0 b w hw)
      (integrable_saddleLossKernel 0 0 b v hv) (hp.mono fun _ h ↦ h.1),
    window_integral_lt (integrable_saddleLossKernel 0 b b v hv)
      (integrable_saddleLossKernel 0 b b w hw) (hp.mono fun _ h ↦ h.2)⟩

theorem gaussian_contactEqualizer_unique {b w v : ℝ} (hb : 0 < b)
    (hw : w ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (heqw : J b b w = J 0 b w) (heqv : J b b v = J 0 b v) : w = v := by
  rcases lt_trichotomy w v with h | h | h
  · obtain ⟨h₁,h₂⟩ := gaussian_contact_risks_strict_weight hb hw hv h
    linarith
  · exact h
  · obtain ⟨h₁,h₂⟩ := gaussian_contact_risks_strict_weight hb hv hw h
    linarith

#print axioms gaussian_contact_risks_strict_weight
#print axioms gaussian_contactEqualizer_unique
end
end MathProofs.SequentialRobustLearning
