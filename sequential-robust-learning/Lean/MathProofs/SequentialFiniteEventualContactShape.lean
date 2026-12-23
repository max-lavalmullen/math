import MathProofs.SequentialFiniteContactTolerance
import Mathlib.Analysis.Convex.Deriv

/-! Subsequential compact-limit arguments can use strict slope and curvature
directly on the actual finite risks. No convergence of posterior derivatives
and no complex normal-family theorem is an assumption. -/
open Filter Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1000000

def finiteFamilyRisk (d : ℕ → ℕ → ℕ → ℝ) (T : ℕ) (a : ℝ) :=
  finiteRisk T (localAccuracy T a) (d T)

theorem eventual_finiteFamily_strictConcave {d : ℕ → ℕ → ℕ → ℝ} {g g₁ g₂ : ℝ → ℝ}
    {l r R A m : ℝ} (hl : 0 ≤ l) (hr : r < R) (hR : R ≤ A) (hm : 0 < m)
    (hd : ∀ᶠ T in atTop, CountForecastAdmissible (d T))
    (hg₁ : ∀ t ∈ Icc l R, HasDerivAt g (g₁ t) t)
    (hg₂ : ∀ t ∈ Icc l R, HasDerivAt g₁ (g₂ t) t)
    (hG : ∀ t ∈ Icc l R, g₂ t ≤ -m)
    (hU : ∀ e > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc l R, |finiteFamilyRisk d T t - g t| ≤ e) :
    ∀ᶠ T in atTop, StrictConcaveOn ℝ (Icc l r) (finiteFamilyRisk d T) := by
  obtain ⟨e,he,hC⟩ := finiteRisk_negative_curvature_tolerance hl hr hR hm
  obtain ⟨N,hN⟩ := exists_nat_ge (2*A^2)
  filter_upwards [eventually_ge_atTop (max N 1),hd,hU e he] with T hT hD hClose
  have hT0 : 0 < T := (le_max_right N 1).trans hT
  have hTN : 2*A^2 ≤ (T:ℝ) := hN.trans (by exact_mod_cast le_trans (le_max_left N 1) hT)
  have hc : ContinuousOn (finiteFamilyRisk d T) (Icc l r) := by
    intro x hx
    have hx' : x ∈ Icc 0 A := ⟨hl.trans hx.1,hx.2.trans (hr.le.trans hR)⟩
    have h := finiteRisk_local_jet₁ hT0 (localVariance_at_least_half hT0 hTN hx').2.2 (d T)
    exact h.continuousAt.continuousWithinAt
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hc
  intro x hx
  have hX := hC (d T) hT0 hTN hD hg₁ hg₂ hG hClose x (interior_subset hx)
  exact hX

theorem eventual_finiteFamily_strictAnti {d : ℕ → ℕ → ℕ → ℝ} {g g₁ : ℝ → ℝ}
    {l r R A m : ℝ} (hl : 0 ≤ l) (hr : r < R) (hR : R ≤ A) (hm : 0 < m)
    (hd : ∀ᶠ T in atTop, CountForecastAdmissible (d T))
    (hg₁ : ∀ t ∈ Icc l R, HasDerivAt g (g₁ t) t)
    (hG : ∀ t ∈ Icc l R, g₁ t ≤ -m)
    (hU : ∀ e > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc l R, |finiteFamilyRisk d T t - g t| ≤ e) :
    ∀ᶠ T in atTop, StrictAntiOn (finiteFamilyRisk d T) (Icc l r) := by
  obtain ⟨e,he,hC⟩ := finiteRisk_negative_slope_tolerance hl hr hR hm
  obtain ⟨N,hN⟩ := exists_nat_ge (2*A^2)
  filter_upwards [eventually_ge_atTop (max N 1),hd,hU e he] with T hT hD hClose
  have hT0 : 0 < T := (le_max_right N 1).trans hT
  have hTN : 2*A^2 ≤ (T:ℝ) := hN.trans (by exact_mod_cast le_trans (le_max_left N 1) hT)
  have hc : ContinuousOn (finiteFamilyRisk d T) (Icc l r) := by
    intro x hx
    have hx' : x ∈ Icc 0 A := ⟨hl.trans hx.1,hx.2.trans (hr.le.trans hR)⟩
    have h := finiteRisk_local_jet₁ hT0 (localVariance_at_least_half hT0 hTN hx').2.2 (d T)
    exact h.continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  intro x hx
  exact hC (d T) hT0 hTN hD hg₁ hG hClose x (interior_subset hx)

#print axioms eventual_finiteFamily_strictConcave
#print axioms eventual_finiteFamily_strictAnti
end
end MathProofs.SequentialRobustLearning
