import MathProofs.BetaLaplaceCalculus

/-! Sign variation for a finite number of simple switches of a signed Laplace density. -/
namespace BetaTails
open Set MeasureTheory
noncomputable section

def laplaceCut (w : ℝ → ℝ) (c : ℝ) (s : ℝ) := (c-s)*w s

def reweightedLaplace (w : ℝ → ℝ) (c k : ℝ) :=
  Real.exp (c*k)*SignedLaplace w k

theorem laplace_cut_admissible {w : ℝ → ℝ} (h : LaplaceAdmissible w) (c : ℝ) :
    LaplaceAdmissible (laplaceCut w c) := by
  have hid : Measurable (fun s : ℝ => c-s) := by fun_prop
  refine ⟨hid.aemeasurable.mul h.1,fun k hk => ?_⟩
  have h₁ := (h.2 k hk).const_mul c
  have h₂ := signed_laplace_abs_moments h hk 1
  refine (h₁.sub h₂).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simp only [Pi.sub_apply,smul_eq_mul,pow_one,abs_of_pos (show 0 < s from hs),laplaceCut]
  ring

theorem reweighted_laplace_derivative {w : ℝ → ℝ} {k : ℝ}
    (h : LaplaceAdmissible w) (c : ℝ) (hk : 0 < k) :
    HasDerivAt (reweightedLaplace w c) (Real.exp (c*k)*SignedLaplace (laplaceCut w c) k) k := by
  have hE : HasDerivAt (fun x : ℝ => Real.exp (c*x)) (Real.exp (c*k)*c) k := by
    simpa using (((hasDerivAt_id k).const_mul c).exp)
  have H := hE.mul (signed_laplace_hasDerivAt h hk)
  apply H.congr_deriv
  have h₁ := (h.2 k hk).const_mul c
  have h₂ := signed_laplace_abs_moments h hk 1
  have h₂' : Integrable (fun s => -s*w s*Real.exp (-k*s)) levelVolume := by
    refine h₂.neg.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [Pi.neg_apply,pow_one,abs_of_pos (show 0 < s from hs)]
    ring
  have he : SignedLaplace (laplaceCut w c) k =
      c * SignedLaplace w k + SignedLaplace (fun s => -s*w s) k := by
    unfold SignedLaplace
    rw [← integral_const_mul,← integral_add h₁ h₂']
    congr 1
    funext s
    simp only [Pi.add_apply,laplaceCut]
    ring
  rw [he]
  ring

theorem signed_laplace_strict_neg {w : ℝ → ℝ} {k a b : ℝ} (h : LaplaceAdmissible w)
    (hk : 0 < k) (ha : 0 ≤ a) (hab : a < b)
    (hw : ∀ᵐ s ∂levelVolume, w s ≤ 0)
    (hStrict : ∀ s ∈ Ioo a b, w s < 0) :
    SignedLaplace w k < 0 := by
  let g := fun s => -(w s * Real.exp (-k*s))
  have hi : Integrable g levelVolume := (h.2 k hk).neg
  have hn : 0 ≤ᵐ[levelVolume] g := hw.mono fun s hs =>
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hs (Real.exp_pos _).le)
  have H : 0 < ∫ s, g s ∂levelVolume := by
    apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
    have hsub : Ioo a b ⊆ Function.support g := fun s hs =>
      (neg_pos.mpr (mul_neg_of_neg_of_pos (hStrict s hs) (Real.exp_pos _))).ne'
    have hu : Ioo a b ⊆ Ioi (0:ℝ) := fun _ hs => ha.trans_lt hs.1
    have hp : 0 < levelVolume (Ioo a b) := by
      rw [levelVolume,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hu,Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hp.trans_le (measure_mono hsub)
  unfold g at H
  rwa [integral_neg,neg_pos] at H

theorem laplace_one_switch_derivative_neg {w : ℝ → ℝ} {c a b k : ℝ}
    (h : LaplaceAdmissible w) (hk : 0 < k) (ha : 0 ≤ a) (hab : a < b)
    (hw : ∀ᵐ s ∂levelVolume, laplaceCut w c s ≤ 0)
    (hw' : ∀ s ∈ Ioo a b, laplaceCut w c s < 0) :
    deriv (reweightedLaplace w c) k < 0 := by
  rw [(reweighted_laplace_derivative h c hk).deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _)
    (signed_laplace_strict_neg (laplace_cut_admissible h c) hk ha hab hw hw')

theorem laplace_one_switch_strictAnti {w : ℝ → ℝ} {c a b : ℝ}
    (h : LaplaceAdmissible w) (ha : 0 ≤ a) (hab : a < b)
    (hw : ∀ᵐ s ∂levelVolume, laplaceCut w c s ≤ 0)
    (hw' : ∀ s ∈ Ioo a b, laplaceCut w c s < 0) :
    StrictAntiOn (reweightedLaplace w c) (Ioi (0:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact continuousOn_of_forall_continuousAt
      (fun _ hk => (reweighted_laplace_derivative h c hk).continuousAt)
  · rw [isOpen_Ioi.interior_eq]
    intro k hk
    exact laplace_one_switch_derivative_neg h hk ha hab hw hw'

theorem laplace_one_switch_root_simple {w : ℝ → ℝ} {c a b k : ℝ}
    (h : LaplaceAdmissible w) (ha : 0 ≤ a) (hab : a < b)
    (hw : ∀ᵐ s ∂levelVolume, laplaceCut w c s ≤ 0)
    (hw' : ∀ s ∈ Ioo a b, laplaceCut w c s < 0)
    (hk : 0 < k) (hzero : SignedLaplace w k = 0) :
    deriv (SignedLaplace w) k < 0 := by
  have hd := laplace_one_switch_derivative_neg h hk ha hab hw hw'
  have he : HasDerivAt (fun x : ℝ => Real.exp (c*x)) (Real.exp (c*k)*c) k := by
    simpa using (((hasDerivAt_id k).const_mul c).exp)
  have H := he.mul (signed_laplace_hasDerivAt h hk)
  have heq : deriv (reweightedLaplace w c) k = Real.exp (c*k)*deriv (SignedLaplace w) k := by
    change deriv ((fun x : ℝ => Real.exp (c*x))*SignedLaplace w) k = _
    rw [H.deriv,(signed_laplace_hasDerivAt h hk).deriv,hzero,mul_zero,zero_add]
  rw [heq] at hd
  exact neg_of_mul_neg_right hd (Real.exp_pos _).le


theorem laplace_one_switch_injective_roots {w : ℝ → ℝ} {c a b x y : ℝ}
    (h : LaplaceAdmissible w) (ha : 0 ≤ a) (hab : a < b)
    (hw : ∀ᵐ s ∂levelVolume, laplaceCut w c s ≤ 0)
    (hS : ∀ s ∈ Ioo a b, laplaceCut w c s < 0)
    (hx : 0 < x) (hy : 0 < y) (hX : SignedLaplace w x = 0) (hY : SignedLaplace w y = 0) :
    x = y := by
  apply (laplace_one_switch_strictAnti h ha hab hw hS).injOn hx hy
  simp [reweightedLaplace,hX,hY]

theorem reweighted_laplace_rolle {w : ℝ → ℝ} {c x y : ℝ}
    (h : LaplaceAdmissible w) (hx : 0 < x) (hxy : x < y)
    (hX : SignedLaplace w x = 0) (hY : SignedLaplace w y = 0) :
    ∃ z ∈ Ioo x y, SignedLaplace (laplaceCut w c) z = 0 := by
  have hcont : ContinuousOn (reweightedLaplace w c) (Icc x y) :=
    continuousOn_of_forall_continuousAt
      (fun z hz => (reweighted_laplace_derivative h c (hx.trans_le hz.1)).continuousAt)
  obtain ⟨z,hz,hD⟩ := exists_deriv_eq_zero hxy hcont (by simp [reweightedLaplace,hX,hY])
  rw [(reweighted_laplace_derivative h c (hx.trans hz.1)).deriv] at hD
  exact ⟨z,hz,(mul_eq_zero.mp hD).resolve_left (Real.exp_pos _).ne'⟩

theorem laplace_two_switch_no_three_roots {w : ℝ → ℝ} {c d a b x y z : ℝ}
    (h : LaplaceAdmissible w) (ha : 0 ≤ a) (hab : a < b)
    (hw : ∀ᵐ s ∂levelVolume, laplaceCut (laplaceCut w c) d s ≤ 0)
    (hS : ∀ s ∈ Ioo a b, laplaceCut (laplaceCut w c) d s < 0)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hX : SignedLaplace w x = 0) (hY : SignedLaplace w y = 0) (hZ : SignedLaplace w z = 0) : False := by
  obtain ⟨u,hu,hU⟩ := reweighted_laplace_rolle (c := c) h hx hxy hX hY
  obtain ⟨v,hv,hV⟩ := reweighted_laplace_rolle (c := c) h (hx.trans hxy) hyz hY hZ
  have H := laplace_one_switch_injective_roots (laplace_cut_admissible h c) ha hab hw hS
    (hx.trans hu.1) ((hx.trans hxy).trans hv.1) hU hV
  exact (hu.2.trans hv.1).ne H

theorem laplace_cut_vanishes_at_stationary_root {w : ℝ → ℝ} {c x : ℝ}
    (h : LaplaceAdmissible w) (hx : 0 < x) (hX : SignedLaplace w x = 0)
    (hD : deriv (SignedLaplace w) x = 0) : SignedLaplace (laplaceCut w c) x = 0 := by
  have hE : HasDerivAt (fun t : ℝ => Real.exp (c*t)) (Real.exp (c*x)*c) x := by
    simpa using (((hasDerivAt_id x).const_mul c).exp)
  have hF : HasDerivAt (SignedLaplace w) 0 x := by
    exact (signed_laplace_hasDerivAt h hx).differentiableAt.hasDerivAt.congr_deriv hD
  have H := (hE.mul hF).deriv
  change deriv (reweightedLaplace w c) x = _ at H
  rw [(reweighted_laplace_derivative h c hx).deriv,hX,mul_zero,mul_zero,add_zero] at H
  exact (mul_eq_zero.mp H).resolve_left (Real.exp_pos _).ne'

theorem laplace_two_switch_stationary_root_unique {w : ℝ → ℝ} {c d a b x y : ℝ}
    (h : LaplaceAdmissible w) (ha : 0 ≤ a) (hab : a < b)
    (hw : ∀ᵐ s ∂levelVolume, laplaceCut (laplaceCut w c) d s ≤ 0)
    (hS : ∀ s ∈ Ioo a b, laplaceCut (laplaceCut w c) d s < 0)
    (hx : 0 < x) (hy : 0 < y) (hX : SignedLaplace w x = 0) (hY : SignedLaplace w y = 0)
    (hD : deriv (SignedLaplace w) x = 0) : x = y := by
  have hCx : SignedLaplace (laplaceCut w c) x = 0 :=
    laplace_cut_vanishes_at_stationary_root h hx hX hD
  rcases lt_trichotomy x y with hxy | he | hyx
  · obtain ⟨z,hz,hZ⟩ := reweighted_laplace_rolle (c := c) h hx hxy hX hY
    exact False.elim (hz.1.ne (laplace_one_switch_injective_roots (laplace_cut_admissible h c)
      ha hab hw hS hx (hx.trans hz.1) hCx hZ))
  · exact he
  · obtain ⟨z,hz,hZ⟩ := reweighted_laplace_rolle (c := c) h hy hyx hY hX
    exact False.elim (hz.2.ne (laplace_one_switch_injective_roots (laplace_cut_admissible h c)
      ha hab hw hS (hy.trans hz.1) hx hZ hCx))


theorem signed_laplace_cut_eq {w : ℝ → ℝ} {c k : ℝ}
    (h : LaplaceAdmissible w) (hk : 0 < k) :
    SignedLaplace (laplaceCut w c) k = c*SignedLaplace w k+deriv (SignedLaplace w) k := by
  have hE : HasDerivAt (fun x : ℝ => Real.exp (c*x)) (Real.exp (c*k)*c) k := by
    simpa using (((hasDerivAt_id k).const_mul c).exp)
  have hD := hE.mul (signed_laplace_hasDerivAt h hk)
  have H := hD.deriv
  change deriv (reweightedLaplace w c) k = _ at H
  rw [(reweighted_laplace_derivative h c hk).deriv] at H
  rw [(signed_laplace_hasDerivAt h hk).deriv]
  apply mul_left_cancel₀ (Real.exp_pos (c*k)).ne'
  linear_combination H

theorem laplace_two_switch_stationary_root_nondegenerate {w : ℝ → ℝ} {c d a b x : ℝ}
    (h : LaplaceAdmissible w) (ha : 0 ≤ a) (hab : a < b)
    (hw : ∀ᵐ s ∂levelVolume, laplaceCut (laplaceCut w c) d s ≤ 0)
    (hS : ∀ s ∈ Ioo a b, laplaceCut (laplaceCut w c) d s < 0)
    (hx : 0 < x) (hX : SignedLaplace w x = 0) (hD : deriv (SignedLaplace w) x = 0) :
    deriv (deriv (SignedLaplace w)) x < 0 := by
  have hwA := signed_laplace_analytic h x hx
  have hCD := laplace_one_switch_root_simple (laplace_cut_admissible h c) ha hab hw hS hx
    (laplace_cut_vanishes_at_stationary_root h hx hX hD)
  have he : SignedLaplace (laplaceCut w c) =ᶠ[nhds x]
      (fun z => c*SignedLaplace w z+deriv (SignedLaplace w) z) := by
    filter_upwards [isOpen_Ioi.eventually_mem (show x ∈ Ioi (0:ℝ) from hx)] with z hz
    exact signed_laplace_cut_eq h hz
  rw [Filter.EventuallyEq.deriv_eq he] at hCD
  have H := (hwA.differentiableAt.hasDerivAt.const_mul c).add
    hwA.deriv.differentiableAt.hasDerivAt
  change deriv ((fun y => c * SignedLaplace w y) + deriv (SignedLaplace w)) x < 0 at hCD
  rwa [H.deriv,hD,mul_zero,zero_add] at hCD

#print axioms reweighted_laplace_derivative
#print axioms laplace_one_switch_strictAnti
#print axioms laplace_one_switch_root_simple
#print axioms laplace_two_switch_no_three_roots
#print axioms laplace_two_switch_stationary_root_unique
#print axioms laplace_two_switch_stationary_root_nondegenerate
end
end BetaTails
