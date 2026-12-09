import MathProofs.BetaMidpointPotential
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact logit coordinate changes for the two halves of the original beta law. -/
namespace BetaTails
open Set MeasureTheory
noncomputable section

theorem logistic_complement (z : ℝ) :
    1-logistic z = (1+Real.exp z)⁻¹ := by
  unfold logistic
  field_simp [show 1 + Real.exp z ≠ 0 by positivity]
  <;> ring

theorem logistic_at_logit {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    logistic (Real.log (x/(1-x))) = x := by
  have h₁ := sub_pos.mpr hx.2
  have hq : 0 < x/(1-x) := div_pos hx.1 h₁
  unfold logistic
  rw [Real.exp_log hq]
  apply (div_eq_iff (by positivity)).2
  field_simp [h₁.ne']
  <;> ring

theorem midpoint_logit_positive {x : ℝ} (hx : x ∈ Ioo (1/2:ℝ) 1) :
    0 < Real.log (x/(1-x)) := by
  apply Real.log_pos
  apply (lt_div_iff₀ (sub_pos.mpr hx.2)).2
  linarith [hx.1]

theorem right_logistic_image :
    logistic '' Ioi (0:ℝ) = Ioo (1/2:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hp := logistic_strictMono (show 0 < z from hz)
    have he : logistic 0 = 1/2 := by norm_num [logistic]
    exact ⟨he ▸ hp,logistic_lt_one z⟩
  · intro hx
    exact ⟨_,midpoint_logit_positive hx,
      logistic_at_logit ⟨(by norm_num : (0:ℝ)<1/2).trans hx.1,hx.2⟩⟩

theorem left_logistic_image :
    (fun z : ℝ => 1-logistic z) '' Ioi (0:ℝ) = Ioo (0:ℝ) (1/2) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h : logistic z ∈ Ioo (1/2:ℝ) 1 := by
      rw [← right_logistic_image]
      exact ⟨z,hz,rfl⟩
    exact ⟨sub_pos.mpr h.2,by linarith [h.1]⟩
  · intro hx
    have h : 1-x ∈ Ioo (1/2:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [← right_logistic_image] at h
    obtain ⟨z,hz,hz'⟩ := h
    exact ⟨z,hz,by change 1-logistic z = x; rw [hz',sub_sub_cancel]⟩

theorem logistic_hasDerivAt (z : ℝ) :
    HasDerivAt logistic (logistic z*(1-logistic z)) z := by
  have HE := Real.hasDerivAt_exp z
  have HH : HasDerivAt (fun z => 1+Real.exp z) (Real.exp z) z := by
    simpa using HE.const_add 1
  apply (HE.div HH (by positivity : 1+Real.exp z ≠ 0)).congr_deriv
  rw [logistic_complement]
  unfold logistic
  field_simp [show 1+Real.exp z ≠ 0 by positivity]
  <;> ring

theorem logistic_left_hasDerivAt (z : ℝ) :
    HasDerivAt (fun z => 1-logistic z) (-(logistic z*(1-logistic z))) z := by
  simpa using (hasDerivAt_const z (1:ℝ)).sub (logistic_hasDerivAt z)

theorem logistic_log_weight (a b z : ℝ) :
    betaLogWeight a b (logistic z) =
      -(a+b)*softplusCentered z+(a-b)/2*z := by
  unfold betaLogWeight
  rw [logistic_complement,Real.log_inv]
  unfold logistic softplusCentered
  rw [Real.log_div (Real.exp_pos z).ne' (by positivity),Real.log_exp]
  ring

theorem logistic_left_log_weight (a b z : ℝ) :
    betaLogWeight a b (1-logistic z) =
      -(a+b)*softplusCentered z-(a-b)/2*z := by
  have h := logistic_log_weight b a z
  unfold betaLogWeight at h ⊢
  rw [sub_sub_cancel]
  linarith only [h,show -(a+b)*softplusCentered z-(a-b)/2*z =
    -(b+a)*softplusCentered z+(b-a)/2*z by ring]

theorem beta_kernel_times_logistic_jacobian {a b k x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (x*(1-x))*betaKernel (k*a) (k*b) x = Real.exp (k*betaLogWeight a b x) := by
  have hx₁ : 0 < x := hx.1
  have hx₂ := sub_pos.mpr hx.2
  have H (q : ℝ) (hq : 0 < q) (w : ℝ) :
      q * q^(w-1) = Real.exp (Real.log q*w) := by
    rw [Real.rpow_def_of_pos hq, ← Real.exp_log hq, Real.log_exp, ← Real.exp_add]
    congr 1
    ring
  unfold betaKernel betaLogWeight
  rw [show x*(1-x)*(x^(k*a-1)*(1-x)^(k*b-1)) =
    (x*x^(k*a-1))*((1-x)*(1-x)^(k*b-1)) by ring,H x hx₁,H (1-x) hx₂, ← Real.exp_add]
  congr 1
  ring

theorem midpoint_right_mass {a b k : ℝ} :
    (∫ x in Ioo (1/2:ℝ) 1, betaKernel (k*a) (k*b) x) =
      ∫ z in Ioi (0:ℝ), Real.exp (-(k*(a+b))*softplusCentered z+(k*(a-b)/2)*z) := by
  rw [← right_logistic_image]
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun z _ => (logistic_hasDerivAt z).hasDerivWithinAt) (logistic_strictMono.monotone.monotoneOn (Ioi (0:ℝ)))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  dsimp only
  rw [smul_eq_mul,beta_kernel_times_logistic_jacobian ⟨logistic_pos z,logistic_lt_one z⟩,
    logistic_log_weight]
  congr 1
  ring

theorem midpoint_left_mass {a b k : ℝ} :
    (∫ x in Ioo (0:ℝ) (1/2), betaKernel (k*a) (k*b) x) =
      ∫ z in Ioi (0:ℝ), Real.exp (-(k*(a+b))*softplusCentered z-(k*(a-b)/2)*z) := by
  rw [← left_logistic_image]
  have hi : InjOn (fun z => 1-logistic z) (Ioi 0) :=
    (sub_right_injective.comp logistic_strictMono.injective).injOn
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun z _ => (logistic_left_hasDerivAt z).hasDerivWithinAt) hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  have hp := logistic_pos z
  have hq := logistic_lt_one z
  have hP : 0 < logistic z*(1-logistic z) := mul_pos hp (sub_pos.mpr hq)
  have hx : 1-logistic z ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hq,by linarith⟩
  dsimp only
  rw [smul_eq_mul,abs_neg,abs_of_pos hP,
    show logistic z*(1-logistic z) = (1-logistic z)*(1-(1-logistic z)) by ring,
    beta_kernel_times_logistic_jacobian hx,logistic_left_log_weight]
  congr 1
  ring

#print axioms midpoint_right_mass
#print axioms midpoint_left_mass
end
end BetaTails
