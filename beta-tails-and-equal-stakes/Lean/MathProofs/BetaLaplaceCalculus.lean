import MathProofs.BetaDensityMeasure
import Mathlib.Probability.Moments.MGFAnalytic

/-! Signed Laplace transforms: rigorous differentiation and analyticity on positive arguments. -/
namespace BetaTails
open Set MeasureTheory ProbabilityTheory Filter
noncomputable section

def SignedLaplace (w : ℝ → ℝ) (k : ℝ) :=
  ∫ s, w s * Real.exp (-k*s) ∂levelVolume

def LaplaceAdmissible (w : ℝ → ℝ) : Prop :=
  AEMeasurable w levelVolume ∧
    ∀ k > (0:ℝ), Integrable (fun s => w s * Real.exp (-k*s)) levelVolume

private theorem laplace_mgf_domain {w : ℝ → ℝ}
    (h : LaplaceAdmissible w) (hn : ∀ s ∈ Ioi (0:ℝ), 0 ≤ w s) :
    Ioi (0:ℝ) ⊆ integrableExpSet (fun s : ℝ => -s) (levelDensityMeasure w) := by
  intro k hk
  change Integrable (fun s : ℝ => Real.exp (k * -s)) (levelDensityMeasure w)
  apply (levelDensity_integrable_iff h.1 hn).2
  simpa only [mul_neg,neg_mul] using h.2 k hk

private theorem laplace_mgf_eq {w : ℝ → ℝ} (hm : AEMeasurable w levelVolume)
    (hn : ∀ s ∈ Ioi (0:ℝ), 0 ≤ w s) :
    mgf (fun s : ℝ => -s) (levelDensityMeasure w) = SignedLaplace w := by
  funext k
  unfold mgf SignedLaplace
  rw [levelDensity_integral hm hn]
  simp only [mul_neg,neg_mul]

private theorem laplace_mgf_interior {w : ℝ → ℝ} {k : ℝ}
    (h : LaplaceAdmissible w) (hn : ∀ s ∈ Ioi (0:ℝ), 0 ≤ w s) (hk : 0 < k) :
    k ∈ interior (integrableExpSet (fun s : ℝ => -s) (levelDensityMeasure w)) := by
  apply interior_mono (laplace_mgf_domain h hn)
  rw [isOpen_Ioi.interior_eq]
  exact hk

theorem nonnegative_laplace_hasDerivAt {w : ℝ → ℝ} (h : LaplaceAdmissible w)
    (hn : ∀ s ∈ Ioi (0:ℝ), 0 ≤ w s) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (SignedLaplace w) (SignedLaplace (fun s => -s*w s) k) k := by
  have H := hasDerivAt_mgf (laplace_mgf_interior h hn hk)
  rw [laplace_mgf_eq h.1 hn,levelDensity_integral h.1 hn] at H
  apply H.congr_deriv
  unfold SignedLaplace
  congr 1
  funext s
  rw [show k * -s = -k*s by ring]
  ring

theorem nonnegative_laplace_analytic {w : ℝ → ℝ} (h : LaplaceAdmissible w)
    (hn : ∀ s ∈ Ioi (0:ℝ), 0 ≤ w s) :
    AnalyticOnNhd ℝ (SignedLaplace w) (Ioi 0) := by
  intro k hk
  rw [← laplace_mgf_eq h.1 hn]
  exact analyticAt_mgf (laplace_mgf_interior h hn hk)

theorem nonnegative_laplace_abs_moments {w : ℝ → ℝ} (h : LaplaceAdmissible w)
    (hn : ∀ s ∈ Ioi (0:ℝ), 0 ≤ w s) {k : ℝ} (hk : 0 < k) (n : ℕ) :
    Integrable (fun s => w s * (|s|^n * Real.exp (-k*s))) levelVolume := by
  have H := integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet
    (laplace_mgf_interior h hn hk) n
  apply (levelDensity_integrable_iff h.1 hn).1 at H
  simpa only [abs_neg,mul_neg,neg_mul] using H

def laplacePositivePart (w : ℝ → ℝ) (s : ℝ) := max (w s) 0
def laplaceNegativePart (w : ℝ → ℝ) (s : ℝ) := max (-w s) 0

theorem laplace_parts_admissible {w : ℝ → ℝ} (h : LaplaceAdmissible w) :
    LaplaceAdmissible (laplacePositivePart w) ∧ LaplaceAdmissible (laplaceNegativePart w) := by
  have hp : AEMeasurable (laplacePositivePart w) levelVolume := h.1.max aemeasurable_const
  have hn : AEMeasurable (laplaceNegativePart w) levelVolume := h.1.neg.max aemeasurable_const
  have hE (k : ℝ) : Measurable (fun s : ℝ => Real.exp (-k*s)) := by fun_prop
  have ht₁ (y : ℝ) : laplacePositivePart w y ≤ |w y| :=
    max_le (le_abs_self _) (abs_nonneg _)
  have ht₂ (y : ℝ) : laplaceNegativePart w y ≤ |w y| :=
    max_le (neg_le_abs _) (abs_nonneg _)
  refine ⟨⟨hp,fun k hk => ?_⟩,⟨hn,fun k hk => ?_⟩⟩
  · apply (h.2 k hk).mono (hp.mul (hE k).aemeasurable).aestronglyMeasurable
    exact ae_of_all _ fun s => by
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      rw [show |laplacePositivePart w s| = laplacePositivePart w s from
        abs_of_nonneg (show 0 ≤ laplacePositivePart w s from le_max_right (w s) 0)]
      exact mul_le_mul_of_nonneg_right (ht₁ s) (Real.exp_pos _).le
  · apply (h.2 k hk).mono (hn.mul (hE k).aemeasurable).aestronglyMeasurable
    exact ae_of_all _ fun s => by
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      rw [show |laplaceNegativePart w s| = laplaceNegativePart w s from
        abs_of_nonneg (show 0 ≤ laplaceNegativePart w s from le_max_right (-w s) 0)]
      exact mul_le_mul_of_nonneg_right (ht₂ s) (Real.exp_pos _).le

theorem laplace_parts_identity (w : ℝ → ℝ) (s : ℝ) :
    laplacePositivePart w s - laplaceNegativePart w s = w s := by
  unfold laplacePositivePart laplaceNegativePart
  rcases le_total 0 (w s) with h | h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem signed_laplace_parts_eq {w : ℝ → ℝ} (h : LaplaceAdmissible w) {k : ℝ} (hk : 0 < k) :
    SignedLaplace w k = SignedLaplace (laplacePositivePart w) k -
      SignedLaplace (laplaceNegativePart w) k := by
  unfold SignedLaplace
  have ⟨hp,hn⟩ := laplace_parts_admissible h
  rw [← integral_sub (hp.2 k hk) (hn.2 k hk)]
  congr 1
  funext s
  rw [← sub_mul,laplace_parts_identity]

theorem signed_laplace_analytic {w : ℝ → ℝ} (h : LaplaceAdmissible w) :
    AnalyticOnNhd ℝ (SignedLaplace w) (Ioi 0) := by
  intro k hk
  have ⟨hp,hn⟩ := laplace_parts_admissible h
  have H := (nonnegative_laplace_analytic hp (fun _ _ => le_max_right _ _) k hk).sub
    (nonnegative_laplace_analytic hn (fun _ _ => le_max_right _ _) k hk)
  have he : (fun x => SignedLaplace (laplacePositivePart w) x -
      SignedLaplace (laplaceNegativePart w) x) =ᶠ[nhds k] SignedLaplace w := by
    filter_upwards [isOpen_Ioi.eventually_mem hk] with x hx using (signed_laplace_parts_eq h hx).symm
  exact H.congr he

theorem signed_laplace_abs_moments {w : ℝ → ℝ} (h : LaplaceAdmissible w)
    {k : ℝ} (hk : 0 < k) (n : ℕ) :
    Integrable (fun s => w s*(|s|^n * Real.exp (-k*s))) levelVolume := by
  have ⟨hp,hn⟩ := laplace_parts_admissible h
  have hp' := nonnegative_laplace_abs_moments hp (fun _ _ => le_max_right _ _) hk n
  have hn' := nonnegative_laplace_abs_moments hn (fun _ _ => le_max_right _ _) hk n
  refine (hp'.sub hn').congr (ae_of_all _ fun s => ?_)
  simp only [Pi.sub_apply]
  rw [← sub_mul,laplace_parts_identity]

theorem signed_laplace_hasDerivAt {w : ℝ → ℝ} (h : LaplaceAdmissible w)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (SignedLaplace w) (SignedLaplace (fun s => -s*w s) k) k := by
  have ⟨hp,hn⟩ := laplace_parts_admissible h
  have H := (nonnegative_laplace_hasDerivAt hp (fun _ _ => le_max_right _ _) hk).sub
    (nonnegative_laplace_hasDerivAt hn (fun _ _ => le_max_right _ _) hk)
  have he : (SignedLaplace (laplacePositivePart w) - SignedLaplace (laplaceNegativePart w)) =ᶠ[nhds k]
      SignedLaplace w := by
    filter_upwards [isOpen_Ioi.eventually_mem (show k ∈ Ioi (0:ℝ) from hk)] with x hx
    exact (signed_laplace_parts_eq h hx).symm
  apply (H.congr_of_eventuallyEq he.symm).congr_deriv
  have hp' := nonnegative_laplace_abs_moments hp (fun _ _ => le_max_right _ _) hk 1
  have hn' := nonnegative_laplace_abs_moments hn (fun _ _ => le_max_right _ _) hk 1
  have hid (u : ℝ → ℝ) :
      (fun s => (-s*u s)*Real.exp (-k*s)) =ᵐ[levelVolume]
        (fun s => -(u s*(|s|^1*Real.exp (-k*s)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [abs_of_pos (show 0 < s from hs),pow_one]
    ring
  have hp'' := hp'.neg.congr (hid _).symm
  have hn'' := hn'.neg.congr (hid _).symm
  unfold SignedLaplace
  rw [← integral_sub hp'' hn'']
  congr 1
  funext s
  have hs := laplace_parts_identity w s
  dsimp only
  linear_combination (-s*Real.exp (-k*s))*hs

#print axioms signed_laplace_analytic
#print axioms signed_laplace_abs_moments
#print axioms signed_laplace_hasDerivAt
end
end BetaTails
