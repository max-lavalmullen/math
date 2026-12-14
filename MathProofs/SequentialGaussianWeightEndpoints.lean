import MathProofs.SequentialGaussianEqualizer
import MathProofs.SequentialGaussianJetContinuity

/-! A nonsingular parametrization of the weight produces the unique
equalizer without relying on any numerical sign table. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

def closedWeightForecast (b w s z : ℝ) : ℝ :=
  let x := b*Real.sqrt s*z
  w*Real.sinh x / (2*(w*Real.cosh x+(1-w)*Real.exp (b^2*s/2)))

private theorem closedWeight_den_pos {w c e : ℝ} (hw : w ∈ Icc 0 1) (hc : 0 < c) (he : 0 < e) :
    0 < w*c+(1-w)*e := by
  rcases eq_or_lt_of_le hw.1 with rfl | hw'
  · simpa using he
  · exact add_pos_of_pos_of_nonneg (mul_pos hw' hc) (mul_nonneg (sub_nonneg.mpr hw.2) he.le)

theorem closedWeightForecast_eq (b s z : ℝ) {w : ℝ} (hw : w ∈ Ioo 0 1) :
    closedWeightForecast b w s z = saddleForecast b w s z := by
  unfold closedWeightForecast saddleForecast
  dsimp only
  have hp : 0 < 2*(Real.cosh (b*Real.sqrt s*z)+(1-w)/w*Real.exp (b^2*s/2)) := by
    exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (Real.cosh_pos _)
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)))
  have hq : 0 < 2*(w*Real.cosh (b*Real.sqrt s*z)+(1-w)*Real.exp (b^2*s/2)) :=
    mul_pos (by norm_num) (closedWeight_den_pos ⟨hw.1.le,hw.2.le⟩ (Real.cosh_pos _) (Real.exp_pos _))
  rw [div_eq_div_iff hq.ne' hp.ne']
  field_simp [hw.1.ne']
  <;> ring

private theorem closedWeightForecast_bounded (b s z : ℝ) {w : ℝ} (hw : w ∈ Icc 0 1) :
    closedWeightForecast b w s z ∈ Icc (-(1:ℝ)/2) (1/2) := by
  let x := b*Real.sqrt s*z
  let e := Real.exp (b^2*s/2)
  have he := mul_nonneg (sub_nonneg.mpr hw.2) (Real.exp_nonneg (b^2*s/2))
  have hd : 0 < 2*(w*Real.cosh x+(1-w)*e) :=
    mul_pos (by norm_num) (closedWeight_den_pos hw (Real.cosh_pos _) (Real.exp_pos _))
  have hp := mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh x).le hw.1
  have hn : -Real.sinh x ≤ Real.cosh x := by simpa using (Real.sinh_lt_cosh (-x)).le
  have hn' := mul_le_mul_of_nonneg_left hn hw.1
  change -(1:ℝ)/2 ≤ w*Real.sinh x / _ ∧ w*Real.sinh x / _ ≤ 1/2
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith

private theorem closedWeightForecast_zero (b s z : ℝ) :
    closedWeightForecast b 0 s z = 0 := by simp [closedWeightForecast]

private theorem closedWeightForecast_one (b s z : ℝ) :
    closedWeightForecast b 1 s z = oracleJet₀ (Real.sqrt s*z) b := by
  simp only [closedWeightForecast,oracleJet₀,one_mul,sub_self,zero_mul,add_zero,
    Real.tanh_eq_sinh_div_cosh]
  rw [show Real.sqrt s*z*b = b*Real.sqrt s*z by ring]
  ring

def closedWeightKernel (a b w : ℝ) (p : ℝ × ℝ) : ℝ :=
  lossJet₀ (Real.sqrt p.1) a p.2 (closedWeightForecast b w p.1 p.2) / 2

def closedWeightRisk (a b w : ℝ) : ℝ :=
  ∫ p, closedWeightKernel a b w p ∂gaussianRiskWindow

theorem closedWeightRisk_eq_J (a b : ℝ) {w : ℝ} (hw : w ∈ Ioo 0 1) :
    closedWeightRisk a b w = J a b w := by
  rw [← integratedSaddleJet_zero_eq_J a b w hw]
  unfold closedWeightRisk integratedSaddleJet
  congr 1
  funext p
  simp [closedWeightKernel,saddleLossKernel,closedWeightForecast_eq _ _ _ hw]

private theorem continuous_closedWeightKernel_observation (a b : ℝ) {w : ℝ} (hw : w ∈ Icc 0 1) :
    Continuous (closedWeightKernel a b w) := by
  have hd : Continuous (fun p : ℝ × ℝ ↦ closedWeightForecast b w p.1 p.2) := by
    unfold closedWeightForecast
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro p
      exact (mul_pos (by norm_num : 0 < (2:ℝ))
        (closedWeight_den_pos hw (Real.cosh_pos (b*Real.sqrt p.1*p.2)) (Real.exp_pos (b^2*p.1/2)))).ne'
  have hT : Continuous Real.tanh := by
    rw [show Real.tanh = (fun z : ℝ ↦ Real.sinh z / Real.cosh z) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun z ↦ (Real.cosh_pos z).ne')
  have hP : Continuous phi := by unfold phi; fun_prop
  unfold closedWeightKernel lossJet₀ observationJet₀ shiftedPhi oracleJet₀
  fun_prop

private theorem closedWeightKernel_norm_bound (a b : ℝ) {w : ℝ} (hw : w ∈ Icc 0 1) :
    ∀ᵐ p ∂gaussianRiskWindow, ‖closedWeightKernel a b w p‖ ≤ gaussianJetEnvelope |a| p.2 := by
  filter_upwards [gaussianRiskWindow_date] with p hp
  have hs : |Real.sqrt p.1| ≤ 1 := by
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt hp.2
  have h := (lossJets_bound (a := a) (z := p.2) (A := |a|) hs le_rfl (closedWeightForecast_bounded b p.1 p.2 hw)).1
  have hE : 0 ≤ gaussianJetEnvelope |a| p.2 := by
    unfold gaussianJetEnvelope
    exact mul_nonneg (by positivity) (mul_nonneg (phi_pos _).le (Real.exp_nonneg _))
  unfold closedWeightKernel
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  linarith only [h,hE]

private theorem integrable_closedWeightKernel (a b : ℝ) {w : ℝ} (hw : w ∈ Icc 0 1) :
    Integrable (closedWeightKernel a b w) gaussianRiskWindow :=
  (gaussianJetEnvelope_prod_integrable (abs_nonneg a)).mono'
    (continuous_closedWeightKernel_observation a b hw).aestronglyMeasurable
    (closedWeightKernel_norm_bound a b hw)

theorem continuousOn_closedWeightRisk (a b : ℝ) : ContinuousOn (closedWeightRisk a b) (Icc 0 1) := by
  intro w hw
  have hW : ∀ᶠ r in 𝓝[Icc (0:ℝ) 1] w, r ∈ Icc (0:ℝ) 1 := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun p ↦ gaussianJetEnvelope |a| p.2)
  · exact hW.mono fun r hr ↦ (continuous_closedWeightKernel_observation a b hr).aestronglyMeasurable
  · exact hW.mono fun r hr ↦ closedWeightKernel_norm_bound a b hr
  · exact gaussianJetEnvelope_prod_integrable (abs_nonneg a)
  · apply Eventually.of_forall
    intro p
    have hd : ContinuousAt (fun r : ℝ ↦ closedWeightForecast b r p.1 p.2) w := by
      unfold closedWeightForecast
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · exact (mul_pos (by norm_num : 0 < (2:ℝ))
          (closedWeight_den_pos hw (Real.cosh_pos (b*Real.sqrt p.1*p.2)) (Real.exp_pos (b^2*p.1/2)))).ne'
    apply ContinuousAt.continuousWithinAt
    unfold closedWeightKernel lossJet₀
    fun_prop

private theorem oracleJet₀_contact_ne_zero {b s z : ℝ} (hb : 0 < b) (hs : 0 < s) (hz : z ≠ 0) :
    oracleJet₀ (Real.sqrt s*z) b ≠ 0 := by
  simp only [oracleJet₀,Real.tanh_eq_sinh_div_cosh,ne_eq,div_eq_zero_iff,
    (Real.cosh_pos _).ne', or_false, show (2:ℝ) ≠ 0 by norm_num]
  intro h
  have hz' := Real.sinh_injective (h.trans Real.sinh_zero.symm)
  exact (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.2 hs).ne' hz) hb.ne') hz'

theorem closedWeightRisk_endpoint_signs {b : ℝ} (hb : 0 < b) :
    closedWeightRisk 0 b 0 < closedWeightRisk b b 0 ∧
      closedWeightRisk b b 1 < closedWeightRisk 0 b 1 := by
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have h (p : ℝ × ℝ) (hs : 0 < p.1) (hz : p.2 ≠ 0) :
      closedWeightKernel 0 b 0 p < closedWeightKernel b b 0 p ∧
        closedWeightKernel b b 1 p < closedWeightKernel 0 b 1 p := by
    have hO := oracleJet₀_contact_ne_zero hb hs hz
    have hP (a : ℝ) : 0 < observationJet₀ (Real.sqrt p.1) a p.2 := add_pos (phi_pos _) (phi_pos _)
    have hz0 : oracleJet₀ (Real.sqrt p.1*p.2) 0 = 0 := by simp [oracleJet₀]
    simp only [closedWeightKernel,closedWeightForecast_zero,closedWeightForecast_one,lossJet₀,hz0,
      sub_zero,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,zero_sub,neg_sq]
    exact ⟨div_pos (mul_pos (hP _) (sq_pos_of_ne_zero hO)) (by norm_num),
      div_pos (mul_pos (hP _) (sq_pos_of_ne_zero hO)) (by norm_num)⟩
  have hp : ∀ᵐ p ∂gaussianRiskWindow,
    closedWeightKernel 0 b 0 p < closedWeightKernel b b 0 p ∧
      closedWeightKernel b b 1 p < closedWeightKernel 0 b 1 p := by
    filter_upwards [gaussianRiskWindow_date,gaussianRiskWindow_observation_ne_zero] with p hs hz
    exact h p hs.1 hz
  exact ⟨window_integral_lt (integrable_closedWeightKernel 0 b h₀) (integrable_closedWeightKernel b b h₀)
      (hp.mono fun _ h ↦ h.1),
    window_integral_lt (integrable_closedWeightKernel b b h₁) (integrable_closedWeightKernel 0 b h₁)
      (hp.mono fun _ h ↦ h.2)⟩

theorem gaussian_contactEqualizer_existsUnique {b : ℝ} (hb : 0 < b) :
    ∃! w : ℝ, w ∈ Ioo 0 1 ∧ J b b w = J 0 b w := by
  let F := fun w ↦ closedWeightRisk b b w - closedWeightRisk 0 b w
  have hF : ContinuousOn F (Icc 0 1) :=
    (continuousOn_closedWeightRisk b b).sub (continuousOn_closedWeightRisk 0 b)
  obtain ⟨h₀,h₁⟩ := closedWeightRisk_endpoint_signs hb
  have hf0 : 0 < F 0 := sub_pos.mpr h₀
  have hf1 : F 1 < 0 := sub_neg.mpr h₁
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' zero_le_one hF
    (show (0:ℝ) ∈ Icc (F 1) (F 0) from ⟨hf1.le,hf0.le⟩)
  have hw' : w ∈ Ioo 0 1 := by
    constructor
    · exact lt_of_le_of_ne hw.1 (fun h ↦ hf0.ne' (h ▸ he))
    · exact lt_of_le_of_ne hw.2 (fun h ↦ hf1.ne (h ▸ he))
  have hE : J b b w = J 0 b w := by
    dsimp [F] at he
    rwa [closedWeightRisk_eq_J b b hw',closedWeightRisk_eq_J 0 b hw',sub_eq_zero] at he
  exact ⟨w,⟨hw',hE⟩,fun v hv ↦ gaussian_contactEqualizer_unique hb hv.1 hw' hv.2 hE⟩

#print axioms closedWeightRisk_endpoint_signs
#print axioms gaussian_contactEqualizer_existsUnique
end
end MathProofs.SequentialRobustLearning
