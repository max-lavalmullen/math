import MathProofs.WassersteinShrinkingRadialCutoff

open Set Metric InnerProductSpace ContinuousLinearMap
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem shrinkingRadialCutoff_one_on_half_closedBall {r : ℝ} (hr : 0 < r)
    {x : E} (hx : x ∈ closedBall (0:E) (r/2)) : shrinkingRadialCutoff r x = 1 := by
  have hnorm : ‖x‖ ≤ r/2 := by simpa only [mem_closedBall,dist_zero_right] using hx
  apply Real.smoothTransition.one_of_one_le
  have h : ‖x‖^2/r^2 ≤ 1/4 := (div_le_iff₀ (by positivity : 0 < r^2)).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnorm) (show 0 ≤ r/2+‖x‖ by positivity)])
  linarith

theorem rellich_nested_cap_cutoffs :
    ∃ C > (0:ℝ), ∀ (y : E) {r : ℝ}, 0 < r →
      ∃ χ ψ : E → ℝ,
        ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport χ ∧ HasCompactSupport ψ ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x ∈ closedBall y r, χ x = 1) ∧
        tsupport χ ⊆ ball y (2*r) ∧ tsupport ψ ⊆ ball y (4*r) ∧
        (∀ x, ‖fderiv ℝ χ x‖ ≤ (C/r)*ψ x^2) ∧
        (∀ x, ‖fderiv ℝ ψ x‖ ≤ C/r) := by
  obtain ⟨A,A0,hA⟩ := shrinkingRadialCutoff_fderiv_bound (d:=d)
  let C := A+1
  have C0 : 0 < C := by dsimp [C]; positivity
  refine ⟨C,C0,?_⟩
  intro y r hr
  let χ (x : E) := shrinkingRadialCutoff (2*r) (x-y)
  let ψ (x : E) := shrinkingRadialCutoff (4*r) (x-y)
  let H := Homeomorph.subRight y
  have h2 : 0 < 2*r := by positivity
  have h4 : 0 < 4*r := by positivity
  have h2s := shrinkingRadialCutoff_smooth (d:=d) (2*r)
  have h4s := shrinkingRadialCutoff_smooth (d:=d) (4*r)
  have hχs : ContDiff ℝ ∞ χ := h2s.comp (contDiff_id.sub contDiff_const)
  have hψs : ContDiff ℝ ∞ ψ := h4s.comp (contDiff_id.sub contDiff_const)
  have sχ := shrinkingRadialCutoff_support (d:=d) h2
  have sψ := shrinkingRadialCutoff_support (d:=d) h4
  have supp_eq (s : ℝ) : tsupport (fun x : E => shrinkingRadialCutoff s (x-y)) =
      H ⁻¹' tsupport (shrinkingRadialCutoff s) := by
    rw [tsupport,tsupport,H.preimage_closure]
    rfl
  have χb : tsupport χ ⊆ ball y (2*r) := by
    rw [supp_eq]
    intro x hx
    have hh : x-y ∈ ball (0:E) (2*r) := sχ.2 hx
    rwa [mem_ball,dist_zero_right,← dist_eq_norm] at hh
  have ψb : tsupport ψ ⊆ ball y (4*r) := by
    rw [supp_eq]
    intro x hx
    have hh : x-y ∈ ball (0:E) (4*r) := sψ.2 hx
    rwa [mem_ball,dist_zero_right,← dist_eq_norm] at hh
  have diff (s : ℝ) (x : E) :
      fderiv ℝ (fun z : E => shrinkingRadialCutoff s (z-y)) x =
        fderiv ℝ (shrinkingRadialCutoff s) (x-y) := by
    have hs := (shrinkingRadialCutoff_smooth (d:=d) s).differentiable (by simp) (x-y)
    have ht := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const y
    refine (hs.hasFDerivAt.comp x ht).fderiv.trans ?_
    exact ContinuousLinearMap.comp_id _
  have χone (x : E) (hx : x ∈ closedBall y r) : χ x = 1 := by
    exact shrinkingRadialCutoff_one_on_half_closedBall h2
      (by simpa [mem_closedBall, dist_zero_right, dist_eq_norm, show 2*r/2 = r by ring] using hx)
  have ψone (x : E) (hx : x ∈ tsupport χ) : ψ x = 1 := by
    exact shrinkingRadialCutoff_one_on_half_closedBall h4
      (by simpa [mem_closedBall,dist_zero_right,dist_eq_norm, show 4*r/2 = 2*r by ring]
        using (ball_subset_closedBall (χb hx) : x ∈ closedBall y (2*r)))
  have hχc : HasCompactSupport χ := sχ.1.comp_homeomorph H
  have hψc : HasCompactSupport ψ := sψ.1.comp_homeomorph H
  refine ⟨χ,ψ,hχs,hψs,hχc,hψc,?_,χone,χb,ψb,?_,?_⟩
  · intro x
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · rw [ψone x hx,one_pow,mul_one,diff]
      exact (hA (2*r) h2 (x-y)).trans ((div_le_div_of_nonneg_left A0 hr (by linarith)).trans
        (div_le_div_of_nonneg_right (by dsimp [C]; linarith) hr.le))
    · rw [fderiv_of_notMem_tsupport ℝ hx,norm_zero]
      positivity
  · intro x
    rw [diff]
    exact (hA (4*r) h4 (x-y)).trans ((div_le_div_of_nonneg_left A0 hr (by linarith)).trans
        (div_le_div_of_nonneg_right (by dsimp [C]; linarith) hr.le))

#print axioms rellich_nested_cap_cutoffs
end
end WassersteinHarmonicMapUniqueness
