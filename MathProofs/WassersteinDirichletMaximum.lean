import MathProofs.WassersteinDirichletComposition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Weak maximum principle in the actual graph closure, using smooth
positive-part detectors. No pointwise differentiation of the weak state. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

def w_positive_detector (K s : ℝ) := ∫ r in 0..s, expNegInvGlue (r-K)

theorem w_positive_detector_deriv (K : ℝ) :
    deriv (w_positive_detector K) = fun s ↦ expNegInvGlue (s-K) := by
  let f := fun r : ℝ ↦ expNegInvGlue (r-K)
  have hf : Continuous f := (expNegInvGlue.contDiff (n := 1)).continuous.comp (continuous_id.sub continuous_const)
  ext s
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).deriv

theorem w_positive_detector_contDiff (K : ℝ) : ContDiff ℝ ∞ (w_positive_detector K) := by
  suffices ContDiff ℝ (∞ + 1) (w_positive_detector K) by simpa using this
  have hf : ContDiff ℝ ∞ (fun r : ℝ ↦ expNegInvGlue (r-K)) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  rw [contDiff_succ_iff_deriv, w_positive_detector_deriv]
  exact ⟨intervalIntegral.differentiable_integral_of_continuous hf.continuous, by simp, hf⟩

theorem w_positive_detector_deriv_bounds (K s : ℝ) :
    0 ≤ deriv (w_positive_detector K) s ∧ ‖deriv (w_positive_detector K) s‖ ≤ 1 := by
  rw [w_positive_detector_deriv]
  refine ⟨expNegInvGlue.nonneg _, ?_⟩
  rw [Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
  by_cases h : s-K ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos h]
  · rw [expNegInvGlue, if_neg h]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge h)))

theorem w_positive_detector_zero {K : ℝ} (hK : 0 ≤ K) {s : ℝ} (hs : s ≤ K) :
    w_positive_detector K s = 0 := by
  unfold w_positive_detector
  calc
    (∫ r in 0..s, expNegInvGlue (r - K)) = ∫ _ in 0..s, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hh : u ≤ max 0 s := (show u ∈ Icc (min 0 s) (max 0 s) from hu).2
      exact expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (hh.trans (max_le hK hs)))
    _ = 0 := by simp

theorem w_positive_detector_pos {K s : ℝ} (hK : 0 ≤ K) (hs : K < s) :
    0 < w_positive_detector K s := by
  let p := w_positive_detector K
  have a := w_positive_detector_zero hK (s := K) le_rfl
  obtain ⟨c,hc,H⟩ := exists_deriv_eq_slope p hs (w_positive_detector_contDiff K).continuous.continuousOn
    ((w_positive_detector_contDiff K).differentiable (by simp)).differentiableOn
  rw [w_positive_detector_deriv] at H
  change expNegInvGlue (c-K) = (w_positive_detector K s - w_positive_detector K K) / (s-K) at H
  have b := expNegInvGlue.pos_of_pos (sub_pos.mpr hc.1)
  rw [H, a, sub_zero] at b
  exact (div_pos_iff_of_pos_right (sub_pos.mpr hs)).mp b

theorem dirichlet_test_upper {Ω : Set E} {R K : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d) (hK : 0 ≤ K)
    (a : zeroDirichletGraph Ω)
    (hsub : ∀ b : zeroDirichletGraph Ω, (∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x) →
      (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) ≤ 0) :
    ∀ᵐ x ∂ℒ, a.val.1 x ≤ K := by
  let p := w_positive_detector K
  have ps := w_positive_detector_contDiff K
  have p0 : p 0 = 0 := w_positive_detector_zero hK hK
  have pn (s : ℝ) := (w_positive_detector_deriv_bounds K s).1
  have pb (s : ℝ) := (w_positive_detector_deriv_bounds K s).2
  have lip : LipschitzWith 1 p :=
    lipschitzWith_of_nnnorm_deriv_le (ps.differentiable (by simp)) pb
  let c (x : E) := deriv p (a.val.1 x)
  have cm : AEStronglyMeasurable c ℒ :=
    (ps.continuous_deriv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable a.val.1)
  have cb : ∀ᵐ x ∂ℒ, ‖c x‖ ≤ 1 := Eventually.of_forall fun _ ↦ pb _
  let b : zeroDirichletGraph Ω :=
    ⟨(lip.compLp p0 a.val.1, w_l2_smul c a.val.2 cm cb), dirichlet_zero_comp ps p0 lip pb a⟩
  have A : ∀ᵐ x ∂ℒ, b.val.1 x = p (a.val.1 x) := lip.coeFn_compLp p0 a.val.1
  have B : ∀ᵐ x ∂ℒ, b.val.2 x = c x • a.val.2 x := w_l2_smul_ae c a.val.2 cm cb
  have pos : ∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x := A.mono fun x hx ↦ by
    rw [hx]
    by_cases h : a.val.1 x ≤ K
    · exact le_of_eq (w_positive_detector_zero hK h).symm
    · exact (w_positive_detector_pos hK (lt_of_not_ge h)).le
  let I (x : E) := inner ℝ (a.val.2 x) (b.val.2 x)
  have Ieq : ∀ᵐ x ∂ℒ, I x = c x * ‖a.val.2 x‖^2 := B.mono fun x bx ↦ by
    simp [I, bx, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have ipos : 0 ≤ᵐ[ℒ] I := Ieq.mono fun x hx ↦ by
    rw [Pi.zero_apply, hx]
    exact mul_nonneg (pn _) (sq_nonneg _)
  have iz : (∫ x, I x) = 0 := le_antisymm (hsub b pos) (integral_nonneg_of_ae ipos)
  have J := (integral_eq_zero_iff_of_nonneg_ae ipos (L2.integrable_inner a.val.2 b.val.2)).mp iz
  have z : b.val.2 = 0 := by
    apply Lp.ext
    filter_upwards [B, Ieq, J, Lp.coeFn_zero E 2 ℒ] with x h₁ h₂ h₃ h₄
    rw [h₄, h₁]
    change I x = 0 at h₃
    rw [h₂] at h₃
    rcases mul_eq_zero.mp h₃ with z|z
    · simp [z]
    · have zz : a.val.2 x = 0 := norm_eq_zero.mp (pow_eq_zero z)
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

#print axioms dirichlet_test_upper
end
end WassersteinHarmonicMapUniqueness
