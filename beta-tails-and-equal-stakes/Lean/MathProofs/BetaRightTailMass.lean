import MathProofs.BetaMeanCDF

/-! Exact representation of a tail above the mean by the right energy branch. -/
namespace BetaTails
open Set MeasureTheory
noncomputable section

theorem mean_right_affine_tail_image {A v : ℝ} (hA : 0 < A) :
    (fun w : ℝ => referenceMean A*(1+w)) '' Ioo v A =
      Ioo (referenceMean A*(1+v)) 1 := by
  let m := referenceMean A
  have hm : 0 < m := (referenceMean_mem hA).1
  have hM : m*(1+A) = 1 := referenceMean_mul_width hA
  change (fun w : ℝ => m*(1+w)) '' Ioo v A = Ioo (m*(1+v)) 1
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨mul_lt_mul_of_pos_left (by linarith [hw.1]) hm,?_⟩
    rw [← hM]
    exact mul_lt_mul_of_pos_left (by linarith [hw.2]) hm
  · intro hx
    have h₁ : 1+v < x/m := (lt_div_iff₀ hm).2 (by simpa only [mul_comm (1+v)] using hx.1)
    have h₂ : x/m < 1+A := (div_lt_iff₀ hm).2 (by simpa only [mul_comm (1+A) m,hM] using hx.2)
    refine ⟨x/m-1,⟨by linarith,by linarith⟩,?_⟩
    change m*(1+(x/m-1)) = x
    rw [show 1+(x/m-1)=x/m by ring,mul_comm,div_mul_cancel₀ _ hm.ne']

theorem rightLevel_tail_image {A v : ℝ} (hA : 0 < A) (hv : v ∈ Ioo 0 A) :
    rightLevel A '' Ioo v A = Ioi (rightLevel A v) := by
  have hpos : rightLevel A v ∈ Ioi (0:ℝ) := by
    rw [← rightLevel_image hA]
    exact ⟨v,hv,rfl⟩
  have hmono := rightLevel_strictMono hA
  ext s
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hmono ⟨hv.1.le,hv.2⟩ ⟨(hv.1.trans hw.1).le,hw.2⟩ hw.1
  · intro hs
    have ⟨hw,hw'⟩ := rightAtLevel_spec hA (hpos.trans hs)
    refine ⟨rightAtLevel A s,⟨?_,hw.2⟩,hw'⟩
    by_contra! h
    have H := hmono.monotoneOn ⟨hw.1.le,hw.2⟩ ⟨hv.1.le,hv.2⟩ h
    exact (not_le_of_gt hs) (hw' ▸ H)

theorem right_shifted_threshold_mass {A κ δ v : ℝ} (hA : 0 < A) (hv : v ∈ Ioo 0 A) :
    (∫ x in Ioo (referenceMean A*(1+v)) (1:ℝ), betaKernel κ (A*κ+δ) x) =
      Real.exp (κ*betaLogPotential A (referenceMean A)) *
        ∫ s in Ioi (rightLevel A v), rightMeanBranchDensity A κ δ s := by
  rw [← mean_right_affine_tail_image hA,← rightLevel_tail_image hA hv,← integral_const_mul]
  have hsub : Ioo v A ⊆ Ioo 0 A := fun _ hw => ⟨hv.1.trans hw.1,hw.2⟩
  have hi : InjOn (fun w : ℝ => referenceMean A*(1+w)) (Ioo v A) := by
    intro w _ y _ h
    exact add_left_cancel (mul_left_cancel₀ (referenceMean_mem hA).1.ne' h)
  have hl := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun w _ => (right_affine_deriv A w).hasDerivWithinAt) hi (betaKernel κ (A*κ+δ))
  have hr := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun w hw => (hasDerivAt_rightLevel hA (hsub hw).1.le (hsub hw).2).hasDerivWithinAt)
    ((rightLevel_strictMono hA).monotoneOn.mono
      (fun _ hw => ⟨(hsub hw).1.le,(hsub hw).2⟩))
    (fun s => Real.exp (κ*betaLogPotential A (referenceMean A)) * rightMeanBranchDensity A κ δ s)
  rw [hl,hr]
  simp only [abs_of_pos (referenceMean_mem hA).1,smul_eq_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro w hw
  dsimp only
  rw [right_mean_branch_jacobian hA (hsub hw)]
  ring

theorem upper_shifted_cdf_as_level_fraction {A κ δ v : ℝ} (hA : 0 < A)
    (hκ : 0 < κ) (hβ : 0 < A*κ+δ) (hv : v ∈ Ioo 0 A) :
    1-betaCDF κ (A*κ+δ) (referenceMean A*(1+v)) =
      (∫ s in Ioi (rightLevel A v), rightMeanBranchDensity A κ δ s) /
      ((∫ s in Ioi (0:ℝ), leftMeanBranchDensity A κ δ s) +
       (∫ s in Ioi (0:ℝ), rightMeanBranchDensity A κ δ s)) := by
  let m := referenceMean A
  let x := m*(1+v)
  let β := A*κ+δ
  let c := Real.exp (κ*betaLogPotential A m)
  have hm := referenceMean_mem hA
  have hx : x ∈ Ioo 0 1 := right_affine_coordinate_mem hA hv
  have hfull := betaKernel_integrable hκ hβ
  have hA1 (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
      IntervalIntegrable (betaKernel κ β) volume 0 q := by
    apply hfull.mono_set
    rw [uIcc_of_le hq.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hq.2.le
  have hA2 (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
      IntervalIntegrable (betaKernel κ β) volume q 1 := by
    apply hfull.mono_set
    rw [uIcc_of_le hq.2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left hq.1.le
  have hsumM := intervalIntegral.integral_add_adjacent_intervals (hA1 m hm) (hA2 m hm)
  have hsumX := intervalIntegral.integral_add_adjacent_intervals (hA1 x hx) (hA2 x hx)
  have hL : (∫ y in (0:ℝ)..m, betaKernel κ β y) =
      c * ∫ s in Ioi (0:ℝ), leftMeanBranchDensity A κ δ s := by
    rw [intervalIntegral.integral_of_le hm.1.le,integral_Ioc_eq_integral_Ioo]
    exact left_shifted_mean_mass hA
  have hR : (∫ y in m..(1:ℝ), betaKernel κ β y) =
      c * ∫ s in Ioi (0:ℝ), rightMeanBranchDensity A κ δ s := by
    rw [intervalIntegral.integral_of_le hm.2.le,integral_Ioc_eq_integral_Ioo]
    exact right_shifted_mean_mass hA
  have hX : (∫ y in x..(1:ℝ), betaKernel κ β y) =
      c * ∫ s in Ioi (rightLevel A v), rightMeanBranchDensity A κ δ s := by
    rw [intervalIntegral.integral_of_le hx.2.le,integral_Ioc_eq_integral_Ioo]
    exact right_shifted_threshold_mass hA hv
  have hI : (∫ y in (0:ℝ)..1, betaKernel κ β y) ≠ 0 := (betaNormalizer_pos hκ hβ).ne'
  change 1-betaCDF κ β x = _
  unfold betaCDF
  rw [one_sub_div hI,← hsumX]
  rw [add_sub_cancel_left,hsumX,hX,← hsumM,hL,hR,← mul_add,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

#print axioms right_shifted_threshold_mass
#print axioms upper_shifted_cdf_as_level_fraction
end
end BetaTails
