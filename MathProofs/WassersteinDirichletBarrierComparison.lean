import MathProofs.WassersteinDirichletMaximum
import MathProofs.WassersteinDirichletBarrierTest

/-! Weak comparison against nonnegative smooth supersolutions,
including barriers with nonzero boundary data. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem w_positive_detector_lip (K : ℝ) : LipschitzWith 1 (w_positive_detector K) :=
  lipschitzWith_of_nnnorm_deriv_le ((w_positive_detector_contDiff K).differentiable (by simp))
    (fun s ↦ (w_positive_detector_deriv_bounds K s).2)

theorem dirichlet_test_pair_upper {Ω : Set E} {R K : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d) (hK : 0 ≤ K)
    (a : U × V)
    (hadm : w_comp_pair (w_positive_detector_contDiff K) (w_positive_detector_zero hK hK)
      (w_positive_detector_lip K) (fun s ↦ (w_positive_detector_deriv_bounds K s).2) a
        ∈ zeroDirichletGraph Ω)
    (hsub : ∀ b : zeroDirichletGraph Ω, (∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x) →
      (∫ x : E, inner ℝ (a.2 x) (b.val.2 x)) ≤ 0) :
    ∀ᵐ x ∂ℒ, a.1 x ≤ K := by
  let p := w_positive_detector K
  have ps := w_positive_detector_contDiff K
  have p0 : p 0 = 0 := w_positive_detector_zero hK hK
  have pn (s : ℝ) := (w_positive_detector_deriv_bounds K s).1
  have pb (s : ℝ) := (w_positive_detector_deriv_bounds K s).2
  have lip : LipschitzWith 1 p :=
    lipschitzWith_of_nnnorm_deriv_le (ps.differentiable (by simp)) pb
  let c (x : E) := deriv p (a.1 x)
  have cm : AEStronglyMeasurable c ℒ :=
    (ps.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable a.1)
  have cb : ∀ᵐ x ∂ℒ, ‖c x‖ ≤ 1 := Eventually.of_forall fun _ ↦ pb _
  let b : zeroDirichletGraph Ω :=
    ⟨(lip.compLp p0 a.1, w_l2_smul c a.2 cm cb), hadm⟩
  have A : ∀ᵐ x ∂ℒ, b.val.1 x = p (a.1 x) := lip.coeFn_compLp p0 a.1
  have B : ∀ᵐ x ∂ℒ, b.val.2 x = c x • a.2 x := w_l2_smul_ae c a.2 cm cb
  have pos : ∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x := A.mono fun x hx ↦ by
    rw [hx]
    by_cases h : a.1 x ≤ K
    · exact le_of_eq (w_positive_detector_zero hK h).symm
    · exact (w_positive_detector_pos hK (lt_of_not_ge h)).le
  let I (x : E) := inner ℝ (a.2 x) (b.val.2 x)
  have Ieq : ∀ᵐ x ∂ℒ, I x = c x * ‖a.2 x‖^2 := B.mono fun x bx ↦ by
    simp [I, bx, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have ipos : 0 ≤ᵐ[ℒ] I := Ieq.mono fun x hx ↦ by
    rw [Pi.zero_apply, hx]
    exact mul_nonneg (pn _) (sq_nonneg _)
  have iz : (∫ x, I x) = 0 := le_antisymm (hsub b pos) (integral_nonneg_of_ae ipos)
  have J := (integral_eq_zero_iff_of_nonneg_ae ipos (L2.integrable_inner a.2 b.val.2)).mp iz
  have z : b.val.2 = 0 := by
    apply Lp.ext
    filter_upwards [B, Ieq, J, Lp.coeFn_zero E 2 ℒ] with x h₁ h₂ h₃ h₄
    rw [h₄, h₁]
    change I x = 0 at h₃
    rw [h₂] at h₃
    rcases mul_eq_zero.mp h₃ with z|z
    · simp [z]
    · have zz : a.2 x = 0 := norm_eq_zero.mp (pow_eq_zero z)
      simp [zz]
  have zb : b.val.1 = 0 := by
    have q := zeroDirichletGraph_poincare hR hΩ hd b
    rw [z, norm_zero, mul_zero] at q
    exact norm_eq_zero.mp (le_antisymm q (norm_nonneg _))
  have B0 : ∀ᵐ x ∂ℒ, b.val.1 x = 0 := by
    rw [zb]
    exact Lp.coeFn_zero ℝ 2 ℒ
  filter_upwards [A, B0] with x hx hy
  by_contra hn
  exact (ne_of_gt (w_positive_detector_pos hK (lt_of_not_ge hn))) (hx.symm.trans hy)

theorem dirichlet_smooth_barrier_comparison {Ω : Set E} {R : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    (a : zeroDirichletGraph Ω)
    (w : E → ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (w₀ : ∀ x, 0 ≤ w x)
    (hsub : ∀ b : zeroDirichletGraph Ω, (∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x) →
      (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) ≤
      ∫ x : E, inner ℝ (gradient w x) (b.val.2 x)) :
    ∀ᵐ x ∂ℒ, a.val.1 x ≤ w x := by
  let v := w_smooth_pair w hw hc
  let g := a.val-v
  have hdg := dirichlet_smooth_barrier_admissible (Ω := Ω) (w_positive_detector_contDiff 0)
    (w_positive_detector_zero (K := 0) le_rfl le_rfl) (w_positive_detector_lip 0)
    (fun s ↦ (w_positive_detector_deriv_bounds 0 s).2)
    (fun s hs ↦ w_positive_detector_zero le_rfl hs) w hw hc w₀ a
  have vg : ∀ᵐ x ∂ℒ, v.2 x = gradient w x := (smooth_gradient_l2 hw hc).coeFn_toLp
  have vz : ∀ᵐ x ∂ℒ, v.1 x = w x := (smooth_test_l2 hw hc).coeFn_toLp
  have hg : ∀ b : zeroDirichletGraph Ω, (∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x) →
        (∫ x : E, inner ℝ (g.2 x) (b.val.2 x)) ≤ 0 := by
    intro b hb
    rw [← L2.inner_def]
    change inner ℝ (a.val.2 - v.2) b.val.2 ≤ 0
    rw [inner_sub_left, L2.inner_def, L2.inner_def, sub_nonpos]
    have ve : (∫ x : E, inner ℝ (v.2 x) (b.val.2 x)) =
        ∫ x : E, inner ℝ (gradient w x) (b.val.2 x) :=
      integral_congr_ae (vg.mono fun x hx ↦ congrArg (fun u ↦ inner ℝ u (b.val.2 x)) hx)
    rw [ve]
    exact hsub b hb
  have q := dirichlet_test_pair_upper hR hΩ hd (K := 0) le_rfl g hdg hg
  change ∀ᵐ x ∂ℒ, (a.val.1-v.1) x ≤ 0 at q
  filter_upwards [q,Lp.coeFn_sub a.val.1 v.1,vz] with x h e f
  rw [e] at h
  change a.val.1 x - v.1 x ≤ 0 at h
  rw [f] at h
  exact sub_nonpos.mp h

#print axioms dirichlet_smooth_barrier_comparison
end
end WassersteinHarmonicMapUniqueness
