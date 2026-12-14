import MathProofs.WassersteinFundamentalFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact distributional test value against arbitrary smooth compact
radial cutoffs, with the dimension/volume normalization kept explicit.
The extension from radial cutoffs to all compact tests is separate. -/
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem smooth_radial_normSq_gradient (F : ℝ → ℝ) {x : E}
    (h : DifferentiableAt ℝ F (‖x‖^2)) :
    gradient (fun y : E ↦ F (‖y‖^2)) x = (2*deriv F (‖x‖^2)) • x := by
  apply ext_inner_right ℝ
  intro v
  rw [gradient_inner_eq_fderiv,real_inner_smul_left]
  have D := h.hasDerivAt.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change fderiv ℝ (F ∘ fun y : E ↦ ‖y‖^2) x v = _
  rw [D.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply]
  change 2 • inner ℝ x v * deriv F (‖x‖^2) = _
  simp only [nsmul_eq_mul]
  ring

set_option maxHeartbeats 1850000 in
theorem sourceFundamentalPotential_radial_cutoff_flux (hd : 2 ≤ d)
    {F : ℝ → ℝ} (sm : ContDiff ℝ ∞ F) {r : ℝ} (hr : 0 < r)
    (off : ∀ t ≥ r^2, F t = 0) :
    (∫ x : E, inner ℝ (gradient (sourceFundamentalPotential (0:E)) x)
        (gradient (fun y : E ↦ F (‖y‖^2)) x) ∂ℒ) =
      fundamentalFluxFactor d*((d:ℝ)*(ℒ).real (ball 0 1))*F 0 := by
  let a := fundamentalFluxFactor d
  let j (t : ℝ) := t^(2-(d:ℝ))*(2*deriv F (t^2))
  let h (t : ℝ) := 2*t*deriv F (t^2)
  have d0 : 0 < d := zero_lt_two.trans_le hd
  have df : 0 < Module.finrank ℝ E := by rwa [finrank_euclideanSpace_fin]
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos df
  have nz : ∀ᵐ x : E ∂ℒ, x ≠ 0 := by
    apply ae_iff.mpr
    have e : {x : E | ¬x ≠ 0} = {0} := by ext x; simp
    rw [e,measure_singleton]
  have eq : (fun x : E ↦ inner ℝ (gradient (sourceFundamentalPotential (0:E)) x)
        (gradient (fun y : E ↦ F (‖y‖^2)) x)) =ᵐ[ℒ] (fun x ↦ -a*j ‖x‖) := by
    filter_upwards [nz] with x hx
    have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [sourceFundamentalPotential_gradient hx,smooth_radial_normSq_gradient F
      (sm.differentiable (by simp) _),sub_zero,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have e : ‖x‖^(-(d:ℝ))*‖x‖^2 = ‖x‖^(2-(d:ℝ)) := by
      have em : ‖x‖^2 = ‖x‖^(2:ℝ) := (Real.rpow_natCast ‖x‖ 2).symm
      rw [em,← Real.rpow_add h0]
      congr 1
      ring
    dsimp [j,a]
    calc
      _ = (-fundamentalFluxFactor d) * (‖x‖^(-(d:ℝ))*‖x‖^2) *
          (2*deriv F (‖x‖^2)) := by ring
      _ = _ := by rw [e]; ring
  have radial : (∫ x : E, j ‖x‖ ∂ℒ) = (d:ℝ)*(ℒ).real (ball 0 1)*(∫ t in Ioi (0:ℝ), h t) := by
    rw [integral_fun_norm_addHaar,finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,← mul_assoc]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have t0 : 0 < t := ht
    change (t^(d-1)) * (t^(2-(d:ℝ))*(2*deriv F (t^2))) = h t
    have e : t^(d-1)*t^(2-(d:ℝ)) = t := by
      rw [← Real.rpow_natCast t (d-1),← Real.rpow_add t0,Nat.cast_sub (by omega : 1 ≤ d)]
      have e₀ : ((d:ℝ)-1)+(2-(d:ℝ)) = 1 := by ring
      rw [Nat.cast_one,e₀,Real.rpow_one]
    rw [← mul_assoc,e]
    dsimp [h]
    ring
  have tail (t : ℝ) (ht : t ∈ Ioi (0:ℝ) \ Ioc 0 r) : h t = 0 := by
    have tt : r < t := lt_of_not_ge (fun hn ↦ ht.2 ⟨ht.1,hn⟩)
    have q : r^2 < t^2 := pow_lt_pow_left₀ tt hr.le (by decide)
    have ev : (fun _ : ℝ ↦ (0:ℝ)) =ᶠ[𝓝 (t^2)] F :=
      Filter.Eventually.mono (Ioi_mem_nhds q) (fun s hs ↦ (off s (show r^2 < s from hs).le).symm)
    have d0 : deriv F (t^2) = 0 := by
      rw [← ev.deriv_eq,deriv_const]
    simp [h,d0]
  have fc : Continuous h :=
    (continuous_const.mul continuous_id).mul
      ((sm.continuous_deriv (by simp)).comp (continuous_id.pow 2))
  have derv (t : ℝ) : HasDerivAt (fun v ↦ F (v^2)) (h t) t := by
    have dt := (hasDerivAt_pow 2 t)
    have u := ((sm.differentiable (by simp) (t^2)).hasDerivAt).comp t dt
    convert u using 1
    simp [h]
    ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ derv t)
    (fc.intervalIntegrable 0 r)
  rw [intervalIntegral.integral_of_le hr.le,off (r^2) le_rfl,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_sub] at ft
  have integral_eq : (∫ t in Ioi (0:ℝ), h t) = -F 0 := by
    exact (setIntegral_eq_of_subset_of_forall_diff_eq_zero (μ:=volume)
      measurableSet_Ioi Ioc_subset_Ioi_self tail).trans ft
  rw [integral_congr_ae eq,integral_const_mul,radial,integral_eq]
  dsimp [a]
  ring

#print axioms sourceFundamentalPotential_radial_cutoff_flux
end
end WassersteinHarmonicMapUniqueness
