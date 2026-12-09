import MathProofs.BetaCentralRootBound
import MathProofs.BetaAnalytic

/-! Transport signed-Laplace curvature to any critical point of the beta CDF. -/
namespace BetaTails
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

def betaCentralCutoff (a b x : ℝ) :=
  rightLevel (a/b) ((1-x)/referenceMean (a/b)-1)

theorem beta_central_cutoff_pos {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : 1/2 < x) (hxm : x < mean a b) : 0 < betaCentralCutoff a b x := by
  let A := a/b
  let m := referenceMean A
  let v := (1-x)/m-1
  have ha := hb.trans hba
  have hA : 0 < A := div_pos ha hb
  have hm : m ∈ Ioo 0 1 := referenceMean_mem hA
  have hm' : m = 1-mean a b := by
    rw [show m=mean b a from referenceMean_eq_mean hb ha]
    unfold mean
    rw [add_comm b a]
    field_simp [(add_pos ha hb).ne']
  have hv₁ : 0 < v := by
    have H : 1 < (1-x)/m := (lt_div_iff₀ hm.1).2 (by rw [one_mul,hm']; linarith)
    exact sub_pos.mpr H
  have hv₂ : v < A := by
    have H : (1-x)/m < 1+A := (div_lt_iff₀ hm.1).2 (by
      rw [mul_comm (1+A),show m*(1+A)=1 from referenceMean_mul_width hA]
      linarith)
    dsimp [v]
    linarith
  change rightLevel A v ∈ Ioi (0:ℝ)
  rw [← rightLevel_image hA]
  exact ⟨v,⟨hv₁,hv₂⟩,rfl⟩

theorem beta_central_atTop_zero {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : 1/2 < x) (hxm : x < mean a b) :
    Tendsto (fixedMeanCDF a b x) atTop (𝓝 0) := by
  have hA := div_pos (hb.trans hba) hb
  have hz := beta_central_cutoff_pos hb hba hx hxm
  have H := (beta_central_tail_tendsto_zero hA hz).comp (tendsto_id.atTop_mul_const hb)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  have H' := beta_reflected_central_formula hb hba hk hx hxm
  dsimp only at H'
  rw [beta_central_marked_integral hA (by exact hz : 0 < rightLevel (a/b) ((1-x)/referenceMean (a/b)-1))] at H'
  exact H'.symm

def betaCentralTotal (a b k : ℝ) :=
  ∫ s, betaCentralDensity (a/b) (k*b) s ∂levelVolume

theorem beta_central_total_pos {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    0 < betaCentralTotal a b k := by
  exact level_integral_pos (beta_central_density_integrable (div_pos ha hb) (mul_pos hk hb))
    (fun _ hs => beta_central_density_pos (div_pos ha hb) hs)

theorem beta_central_total_analytic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AnalyticOnNhd ℝ (betaCentralTotal a b) (Ioi 0) := by
  let A := a/b
  have hA : 0 < A := div_pos ha hb
  have hEq (k s : ℝ) : betaCentralDensity A k s = betaCentralDensity A 0 s * Real.exp (-k*s) := by
    simpa only [sub_zero] using beta_central_density_tilt A 0 k s
  have hW : LaplaceAdmissible (betaCentralDensity A 0) := by
    refine ⟨(beta_central_density_measurable hA).aemeasurable,fun k hk => ?_⟩
    simp_rw [← hEq]
    exact beta_central_density_integrable hA hk
  intro k hk
  have hC : AnalyticAt ℝ (fun t : ℝ => t*b) k := analyticAt_id.mul analyticAt_const
  have H := AnalyticAt.comp (f := fun t : ℝ => t*b)
    (signed_laplace_analytic hW (k*b) (mul_pos hk hb)) hC
  have he : (SignedLaplace (betaCentralDensity A 0) ∘ fun t : ℝ => t*b) =
      betaCentralTotal a b := by
    funext t
    simp only [Function.comp_apply,SignedLaplace,betaCentralTotal,← hEq]
    rfl
  rwa [he] at H

theorem beta_central_level_identity {a b x ℓ k : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : 1/2 < x) (hxm : x < mean a b) (hk : 0 < k) :
    SignedLaplace (betaCentralSigned (a/b) (betaCentralCutoff a b x) ℓ) (k*b) =
      betaCentralTotal a b k*(fixedMeanCDF a b x k-ℓ) := by
  have ha := hb.trans hba
  have hA := div_pos ha hb
  have hz := beta_central_cutoff_pos hb hba hx hxm
  have hf := beta_reflected_central_formula hb hba hk hx hxm
  dsimp only at hf
  rw [beta_central_marked_integral hA (by exact hz : 0 < rightLevel (a/b) ((1-x)/referenceMean (a/b)-1))] at hf
  rw [beta_central_signed_formula hA hz (mul_pos hk hb),hf]
  have hP : (∫ s, betaCentralDensity (a/b) (k*b) s ∂levelVolume) ≠ 0 :=
    (beta_central_total_pos ha hb hk).ne'
  unfold betaCentralTotal betaCentralCutoff
  field_simp [hP]
  <;> ring

theorem fixedMeanCDF_pos {a b x k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hx : 0 < x) (hx₁ : x < 1) :
    0 < fixedMeanCDF a b x k := by
  have hA := mul_pos hk ha
  have hB := mul_pos hk hb
  have hI : IntervalIntegrable (betaKernel (k*a) (k*b)) volume 0 x := by
    apply (betaKernel_integrable hA hB).mono_set
    rw [uIcc_of_le hx.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx₁.le
  apply div_pos _ (betaNormalizer_pos hA hB)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hI _ hx
  intro y hy
  exact mul_pos (Real.rpow_pos_of_pos hy.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr (hy.2.trans hx₁)) _)

theorem beta_central_critical_nondegenerate {a b x k : ℝ}
    (hb : 0 < b) (hba : b < a) (hx : 1/2 < x) (hxm : x < mean a b) (hk : 0 < k)
    (hD : deriv (fixedMeanCDF a b x) k = 0) :
    deriv (deriv (fixedMeanCDF a b x)) k < 0 := by
  let F := fixedMeanCDF a b x
  let D := betaCentralTotal a b
  let A := a/b
  let z := betaCentralCutoff a b x
  let ℓ := F k
  let L := SignedLaplace (betaCentralSigned A z ℓ)
  have ha := hb.trans hba
  have hA : 1 < A := (lt_div_iff₀ hb).2 (by simpa using hba)
  have hz : 0 < z := beta_central_cutoff_pos hb hba hx hxm
  have hx₁ : x < 1 := hxm.trans ((div_lt_one (add_pos ha hb)).2 (by linarith))
  have hx₀ : 0 < x := (by norm_num : (0:ℝ)<1/2).trans hx
  have hℓ : 0 < ℓ := fixedMeanCDF_pos ha hb hk hx₀ hx₁
  have hL := signed_laplace_analytic (beta_central_signed_admissible (ℓ := ℓ) (zero_lt_one.trans hA) hz)
  have hF := fixedMeanCDF_analytic ha hb hx₀.le hx₁.le
  have hT := beta_central_total_analytic ha hb
  have hEq : (fun t => L (t*b)) =ᶠ[𝓝 k] (fun t => D t*(F t-ℓ)) := by
    filter_upwards [isOpen_Ioi.eventually_mem (show k ∈ Ioi (0:ℝ) from hk)] with t ht
    exact beta_central_level_identity hb hba hx hxm ht
  have hzEq : L (k*b) = 0 := by
    have H : L (k*b) = D k*(F k-ℓ) := hEq.self_of_nhds
    simp [ℓ] at H
    exact H
  have hDer : (fun t => deriv L (t*b)*b) =ᶠ[𝓝 k]
      (fun t => deriv D t*(F t-ℓ)+D t*deriv F t) := by
    filter_upwards [isOpen_Ioi.eventually_mem (show k ∈ Ioi (0:ℝ) from hk)] with t ht
    have hR : (fun y => L (y*b)) =ᶠ[𝓝 t] (fun y => D y*(F y-ℓ)) := by
      filter_upwards [isOpen_Ioi.eventually_mem ht] with y hy
      exact beta_central_level_identity hb hba hx hxm hy
    have hdL := (hL (t*b) (mul_pos ht hb)).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id t).mul_const b)
    have hdR := (hT t ht).differentiableAt.hasDerivAt.mul
      ((hF t ht).differentiableAt.hasDerivAt.sub_const ℓ)
    simpa only [one_mul] using (hdL.congr_of_eventuallyEq hR.symm).unique hdR
  have hDL : deriv L (k*b) = 0 := by
    have h := hDer.self_of_nhds
    change deriv L (k*b)*b = deriv D k*(F k-ℓ)+D k*deriv F k at h
    have hD' : deriv F k = 0 := hD
    simp [ℓ,hD'] at h
    exact h.resolve_right hb.ne'
  have hc := (beta_central_signed_root_bound hA hz hℓ).2.2.1 (k*b) (mul_pos hk hb) hzEq hDL
  have hdL := ((hL (k*b) (mul_pos hk hb)).deriv.differentiableAt.hasDerivAt.comp k
    ((hasDerivAt_id k).mul_const b)).mul_const b
  have hdR := (((hT k hk).deriv.differentiableAt.hasDerivAt).mul
    ((hF k hk).differentiableAt.hasDerivAt.sub_const ℓ)).add
    (((hT k hk).differentiableAt.hasDerivAt).mul ((hF k hk).deriv.differentiableAt.hasDerivAt))
  have h2 := (hdL.congr_of_eventuallyEq hDer.symm).unique hdR
  have hD' : deriv F k = 0 := hD
  have h2' : (deriv (deriv L) (k*b)*b)*b = D k*deriv (deriv F) k := by
    change (deriv (deriv L) (k*b)*(1*b))*b =
      deriv (deriv D) k*(F k-ℓ)+deriv D k*deriv F k+
        (deriv D k*deriv F k+D k*deriv (deriv F) k) at h2
    simpa only [ℓ,sub_self,mul_zero,zero_add,hD',one_mul] using h2
  have hneg : D k*deriv (deriv F) k < 0 := by
    rw [← h2']
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc hb) hb
  exact neg_of_mul_neg_right hneg (beta_central_total_pos ha hb hk).le


theorem beta_central_stationary_level {a b x k : ℝ}
    (hb : 0 < b) (hba : b < a) (hx : 1/2 < x) (hxm : x < mean a b) (hk : 0 < k)
    (hD : deriv (fixedMeanCDF a b x) k = 0) :
    1-mean a b < fixedMeanCDF a b x k ∧
      ∀ t > 0, fixedMeanCDF a b x t = fixedMeanCDF a b x k → t=k := by
  let F := fixedMeanCDF a b x
  let D := betaCentralTotal a b
  let A := a/b
  let z := betaCentralCutoff a b x
  let ℓ := F k
  let L := SignedLaplace (betaCentralSigned A z ℓ)
  have ha := hb.trans hba
  have hA : 1 < A := (lt_div_iff₀ hb).2 (by simpa using hba)
  have hz : 0 < z := beta_central_cutoff_pos hb hba hx hxm
  have hx₁ : x < 1 := hxm.trans ((div_lt_one (add_pos ha hb)).2 (by linarith))
  have hx₀ : 0 < x := (by norm_num : (0:ℝ)<1/2).trans hx
  have hℓ : 0 < ℓ := fixedMeanCDF_pos ha hb hk hx₀ hx₁
  have hL := signed_laplace_analytic (beta_central_signed_admissible (ℓ := ℓ) (zero_lt_one.trans hA) hz)
  have hF := fixedMeanCDF_analytic ha hb hx₀.le hx₁.le
  have hT := beta_central_total_analytic ha hb
  have hEq : (fun t => L (t*b)) =ᶠ[𝓝 k] (fun t => D t*(F t-ℓ)) := by
    filter_upwards [isOpen_Ioi.eventually_mem (show k ∈ Ioi (0:ℝ) from hk)] with t ht
    exact beta_central_level_identity hb hba hx hxm ht
  have hzEq : L (k*b) = 0 := by
    have H : L (k*b) = D k*(F k-ℓ) := hEq.self_of_nhds
    simpa [ℓ] using H
  have hdL := (hL (k*b) (mul_pos hk hb)).differentiableAt.hasDerivAt.comp k
    ((hasDerivAt_id k).mul_const b)
  have hdR := (hT k hk).differentiableAt.hasDerivAt.mul
    ((hF k hk).differentiableAt.hasDerivAt.sub_const ℓ)
  have hDer := (hdL.congr_of_eventuallyEq hEq.symm).unique hdR
  have hDL : deriv L (k*b) = 0 := by
    change deriv L (k*b)*(1*b) = deriv D k*(F k-ℓ)+D k*deriv F k at hDer
    have hD' : deriv F k = 0 := hD
    simp [ℓ,hD'] at hDer
    exact hDer.resolve_right hb.ne'
  have hm : referenceMean A = 1-mean a b := by
    rw [show referenceMean A=mean b a from referenceMean_eq_mean hb ha]
    unfold mean
    rw [add_comm b a]
    field_simp [(add_pos ha hb).ne']
  refine ⟨?_,?_⟩
  · rw [← hm]
    by_contra! H
    have ⟨hW,hS⟩ := beta_central_signed_one_switch hA hz hℓ H
    have h := laplace_one_switch_root_simple
      (beta_central_signed_admissible (zero_lt_one.trans hA) hz) le_rfl hz hW hS
      (mul_pos hk hb) hzEq
    exact h.ne hDL
  · intro t ht hEq'
    have hTz : L (t*b) = 0 := by
      have H : L (t*b) = D t*(F t-ℓ) := beta_central_level_identity hb hba hx hxm ht
      change F t = ℓ at hEq'
      rwa [hEq',sub_self,mul_zero] at H
    have eq := (beta_central_signed_root_bound hA hz hℓ).2.1 (k*b) (t*b)
      (mul_pos hk hb) (mul_pos ht hb) hzEq hTz hDL
    exact (mul_right_cancel₀ hb.ne' eq).symm

#print axioms beta_central_atTop_zero
#print axioms beta_central_critical_nondegenerate
#print axioms beta_central_stationary_level
end
end BetaTails
