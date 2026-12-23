import MathProofs.BetaAnalytic

/-! The centered softplus potential and exact rescaled likelihood ordering. -/
namespace BetaTails
open Set
noncomputable section

def softplusCentered (z : ℝ) : ℝ := Real.log (1+Real.exp z) - z/2

def logistic (z : ℝ) : ℝ := Real.exp z / (1+Real.exp z)

theorem logistic_pos (z : ℝ) : 0 < logistic z :=
  div_pos (Real.exp_pos z) (by positivity)

theorem logistic_lt_one (z : ℝ) : logistic z < 1 := by
  unfold logistic
  exact (div_lt_one (by positivity)).2 (by linarith)

theorem logistic_strictMono : StrictMono logistic := by
  intro x y hxy
  unfold logistic
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h := Real.exp_lt_exp.mpr hxy
  linarith only [h,show Real.exp x*(1+Real.exp y)-Real.exp y*(1+Real.exp x) =
    Real.exp x-Real.exp y by ring]

theorem hasDerivAt_softplusCentered (z : ℝ) :
    HasDerivAt softplusCentered (logistic z-1/2) z := by
  have h : HasDerivAt (fun x => 1+Real.exp x) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add 1
  have H := (h.log (by positivity : (1+Real.exp z) ≠ 0)).sub ((hasDerivAt_id z).div_const 2)
  simpa [softplusCentered,logistic,div_eq_mul_inv,mul_comm] using H

theorem softplusCentered_even (z : ℝ) : softplusCentered (-z) = softplusCentered z := by
  unfold softplusCentered
  have he : 1+Real.exp (-z) = (1+Real.exp z)/(Real.exp z) := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos z).ne']
    <;> ring
  rw [he,Real.log_div (by positivity) (Real.exp_pos z).ne',Real.log_exp]
  ring

theorem softplusCentered_strictMonoOn : StrictMonoOn softplusCentered (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact (continuous_iff_continuousAt.2 fun _ => (hasDerivAt_softplusCentered _).continuousAt).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_softplusCentered x).deriv]
    have h := logistic_strictMono (show 0 < x from hx)
    have hz : logistic 0 = 1/2 := by norm_num [logistic]
    linarith

theorem rescaled_midpoint_log_ratio_strict {s k₁ k₂ : ℝ} (hs : 0 < s)
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    StrictMonoOn (fun y => s*(k₁*softplusCentered (y/k₁)-k₂*softplusCentered (y/k₂)))
      (Ici 0) := by
  have hk₂ := hk₁.trans hk
  have h (y : ℝ) (k : ℝ) (hk' : 0 < k) :
      HasDerivAt (fun y => k*softplusCentered (y/k)) (logistic (y/k)-1/2) y := by
    have H := ((hasDerivAt_softplusCentered (y/k)).comp y
      ((hasDerivAt_id y).div_const k)).const_mul k
    apply H.congr_deriv
    field_simp [hk'.ne'] <;> ring
  have hD (y : ℝ) : HasDerivAt
      (fun y => s*(k₁*softplusCentered (y/k₁)-k₂*softplusCentered (y/k₂)))
      (s * (logistic (y/k₁)-logistic (y/k₂))) y := by
    apply (((h y k₁ hk₁).sub (h y k₂ hk₂)).const_mul s).congr_deriv
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact (continuous_iff_continuousAt.2 fun x => (hD x).continuousAt).continuousOn
  · intro y hy
    rw [interior_Ici] at hy
    rw [(hD y).deriv]
    exact mul_pos hs (sub_pos.mpr (logistic_strictMono
      (div_lt_div_of_pos_left (show 0 < y from hy) hk₁ hk)))

#print axioms softplusCentered_even
#print axioms softplusCentered_strictMonoOn
#print axioms rescaled_midpoint_log_ratio_strict
end
end BetaTails
