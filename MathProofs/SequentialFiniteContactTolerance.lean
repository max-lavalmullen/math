import MathProofs.SequentialRealCurvatureTransfer
import MathProofs.SequentialFiniteDerivativeEnvelope

/-! For the actual finite experiment, uniform closeness of risk values on
a compact interval is sufficient to carry over strict slope and curvature. -/
open Set Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1300000

theorem finiteRisk_local_deriv₂_eq {T : ℕ} {a : ℝ} (hT : 0 < T)
    (ha : |localAccuracy T a| < 1) (d : ℕ → ℕ → ℝ) :
    deriv (deriv (fun x ↦ finiteRisk T (localAccuracy T x) d)) a =
      averageFairRisk (fun t z p ↦ localRiskIntegrand₂ T t a z p) T d := by
  have hnear : (fun x ↦ averageFairRisk (fun t z p ↦ localRiskIntegrand₁ T t x z p) T d)
      =ᶠ[nhds a] deriv (fun x ↦ finiteRisk T (localAccuracy T x) d) := by
    have hc := (localAccuracy_deriv T a).continuousAt.abs
    filter_upwards [hc.eventually (p := fun y ↦ y < 1) (gt_mem_nhds ha)] with x hx
    exact (finiteRisk_local_jet₁ hT hx d).deriv.symm
  exact ((finiteRisk_local_jet₂ hT ha d).congr_of_eventuallyEq hnear.symm).deriv

theorem finiteRisk_negative_curvature_tolerance {l r R A m : ℝ}
    (hl : 0 ≤ l) (hr : r < R) (hR : R ≤ A) (hm : 0 < m) :
    ∃ e > 0, ∀ {T : ℕ} (d : ℕ → ℕ → ℝ) {g g₁ g₂ : ℝ → ℝ},
      0 < T → 2*A^2 ≤ (T:ℝ) → CountForecastAdmissible d →
      (∀ t ∈ Icc l R, HasDerivAt g (g₁ t) t) →
      (∀ t ∈ Icc l R, HasDerivAt g₁ (g₂ t) t) →
      (∀ t ∈ Icc l R, g₂ t ≤ -m) →
      (∀ t ∈ Icc l R, |finiteRisk T (localAccuracy T t) d-g t| ≤ e) →
      ∀ x ∈ Icc l r, deriv (deriv (fun t ↦ finiteRisk T (localAccuracy T t) d)) x < 0 := by
  let M := 64*(1+A)
  let C := 88*M^3*(2*Real.exp ((M+3)^2/2))
  by_cases hA : 0 ≤ A
  · have hC : 0 ≤ C := by positivity
    obtain ⟨e,he,hE⟩ := uniform_negative_curvature_tolerance hr hm hC
    refine ⟨e,he,?_⟩
    intro T d g g₁ g₂ hT hTa hd hg₁ hg₂ hG hClose x hx
    have H (t : ℝ) (ht : t ∈ Icc l R) : t ∈ Icc 0 A := ⟨hl.trans ht.1,ht.2.trans hR⟩
    have hN (t : ℝ) (ht : t ∈ Icc l R) : |localAccuracy T t| < 1 :=
      (localVariance_at_least_half hT hTa (H t ht)).2.2
    have hNx := hN x ⟨hx.1,hx.2.trans hr.le⟩
    rw [finiteRisk_local_deriv₂_eq hT hNx d]
    apply hE (fun t ht ↦ finiteRisk_local_jet₁ hT (hN t ht) d)
      (fun t ht ↦ finiteRisk_local_jet₂ hT (hN t ht) d)
      (fun t ht ↦ finiteRisk_local_jet₃ hT (hN t ht) d)
      (fun t ht ↦ (finiteRisk_uniform_jet₂₃_bound hT hTa (H t ht) hd).2)
      hg₁ hg₂ hG hClose x hx
  · refine ⟨1,zero_lt_one,?_⟩
    intro T d g g₁ g₂ hT hTa hd hg₁ hg₂ hG hClose x hx
    exact (hA (hl.trans (hx.1.trans (hx.2.trans (hr.le.trans hR))))).elim

theorem finiteRisk_negative_slope_tolerance {l r R A m : ℝ}
    (hl : 0 ≤ l) (hr : r < R) (hR : R ≤ A) (hm : 0 < m) :
    ∃ e > 0, ∀ {T : ℕ} (d : ℕ → ℕ → ℝ) {g g₁ : ℝ → ℝ},
      0 < T → 2*A^2 ≤ (T:ℝ) → CountForecastAdmissible d →
      (∀ t ∈ Icc l R, HasDerivAt g (g₁ t) t) →
      (∀ t ∈ Icc l R, g₁ t ≤ -m) →
      (∀ t ∈ Icc l R, |finiteRisk T (localAccuracy T t) d-g t| ≤ e) →
      ∀ x ∈ Icc l r, deriv (fun t ↦ finiteRisk T (localAccuracy T t) d) x < 0 := by
  let M := 64*(1+A)
  let C := 88*M^3*(2*Real.exp ((M+3)^2/2))
  by_cases hA : 0 ≤ A
  · have hC : 0 ≤ C := by positivity
    obtain ⟨e,he,hE⟩ := uniform_negative_slope_tolerance hr hm hC
    refine ⟨e,he,?_⟩
    intro T d g g₁ hT hTa hd hg₁ hG hClose x hx
    have H (t : ℝ) (ht : t ∈ Icc l R) : t ∈ Icc 0 A := ⟨hl.trans ht.1,ht.2.trans hR⟩
    have hN (t : ℝ) (ht : t ∈ Icc l R) : |localAccuracy T t| < 1 :=
      (localVariance_at_least_half hT hTa (H t ht)).2.2
    have hNx := hN x ⟨hx.1,hx.2.trans hr.le⟩
    rw [(finiteRisk_local_jet₁ hT hNx d).deriv]
    apply hE (fun t ht ↦ finiteRisk_local_jet₁ hT (hN t ht) d)
      (fun t ht ↦ finiteRisk_local_jet₂ hT (hN t ht) d)
      (fun t ht ↦ (finiteRisk_uniform_jet₂₃_bound hT hTa (H t ht) hd).1)
      hg₁ hG hClose x hx
  · refine ⟨1,zero_lt_one,?_⟩
    intro T d g g₁ hT hTa hd hg₁ hG hClose x hx
    exact (hA (hl.trans (hx.1.trans (hx.2.trans (hr.le.trans hR))))).elim

#print axioms finiteRisk_negative_slope_tolerance
#print axioms finiteRisk_negative_curvature_tolerance
end
end MathProofs.SequentialRobustLearning
