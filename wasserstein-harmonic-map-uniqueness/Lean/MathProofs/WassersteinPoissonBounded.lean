import MathProofs.WassersteinDirichletBarrierComparison
import MathProofs.WassersteinPoissonOrder
import MathProofs.WassersteinZeroDirichletSupport

/-! Nonnegative bounded Poisson sources have bounded zero-Dirichlet
solutions. A globally nonnegative cut-off quadratic in one unit
direction is an exact supersolution on the entire bounded source. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)

theorem poisson_enclosing_barrier {Ω : Set E} {R M : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall 0 R) (hmΩ : MeasurableSet Ω)
    (hd : 0 < d) (hM : 0 ≤ M) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ M * (R+2)^2 / 2) ∧
      ∃ q : E → ℝ, MemLp q 2 ℒ ∧ (∀ x ∈ Ω, q x = M) ∧
        (∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (gradient w x) (b.val.2 x)) =
          ∫ x : E, q x * b.val.1 x) := by
  let e : E := EuclideanSpace.single ⟨0,hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  let L : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E e
  have Lee : L e = 1 := by
    rw [show L e = inner ℝ e e from InnerProductSpace.toDual_apply, real_inner_self_eq_norm_sq, he]
    norm_num
  have Lbound (x : E) : ‖L x‖ ≤ ‖x‖ := by
    change ‖inner ℝ e x‖ ≤ ‖x‖
    simpa [he] using norm_inner_le_norm (𝕜 := ℝ) e x
  let φ : ContDiffBump (0 : E) := ⟨R+1,R+2,by linarith,by linarith⟩
  have φs : ContDiff ℝ ∞ (φ : E → ℝ) := φ.contDiff
  have inφ {x : E} (hx : x ∈ Ω) : x ∈ Metric.ball (0 : E) (R+1) :=
    Metric.closedBall_subset_ball (by linarith) (hΩ hx)
  let Q (x : E) := M/2 * ((R+2)^2 - (L x)^2)
  let w (x : E) := φ x * Q x
  let χ (x : E) := φ x * L x
  let q (x : E) := M * φ x
  have wh : ContDiff ℝ ∞ w := φs.mul (contDiff_const.mul (contDiff_const.sub (L.contDiff.pow 2)))
  have χh : ContDiff ℝ ∞ χ := φs.mul L.contDiff
  have wC : HasCompactSupport w := φ.hasCompactSupport.mul_right
  have zC : HasCompactSupport χ := φ.hasCompactSupport.mul_right
  have qm : MemLp q 2 ℒ :=
    (continuous_const.mul φ.continuous).memLp_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have heq {x : E} (hx : x ∈ Ω) : ⇑φ =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
    φ.eventuallyEq_one_of_mem_ball (inφ hx)
  have qeq (x : E) (hx : x ∈ Ω) : q x = M := by
    simp [q, (heq hx).eq_of_nhds]
  have wQ {x : E} (hx : x ∈ Ω) : w =ᶠ[𝓝 x] Q :=
    (heq hx).mono fun y hy ↦ by simp [w, hy]
  have χL {x : E} (hx : x ∈ Ω) : χ =ᶠ[𝓝 x] L :=
    (heq hx).mono fun y hy ↦ by simp [χ, hy]
  have HQ (x : E) : gradient Q x = (-(M * L x)) • e := by
    have A : HasFDerivAt Q ((-(M * L x)) • L) x := by
      convert (hasFDerivAt_const (c := M/2) (x := x)).mul
        ((hasFDerivAt_const (c := (R+2)^2) (x := x)).sub (L.hasFDerivAt.pow 2)) using 1
      ext y
      simp
      ring
    simp [gradient, A.fderiv, L]
  have Gw (x : E) (hx : x ∈ Ω) : gradient w x = (-(M * L x)) • e := by
    unfold gradient at HQ ⊢
    rw [(wQ hx).fderiv_eq]
    exact HQ x
  have χder (x : E) (hx : x ∈ Ω) : fderiv ℝ χ x e = 1 := by
    rw [(χL hx).fderiv_eq, L.fderiv, Lee]
  refine ⟨w,wh,wC,?_,?_,q,qm,qeq,?_⟩
  · intro x
    by_cases z : φ x = 0
    · simp [w,z]
    · have hz : ‖x‖ < R+2 := by
        have hh : x ∈ Function.support φ := z
        rw [φ.support_eq] at hh
        simpa [Metric.mem_ball,φ] using hh
      change 0 ≤ φ x * (M/2 * ((R+2)^2 - (L x)^2))
      refine mul_nonneg φ.nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ?_))
      calc
        (L x)^2 = |L x|^2 := (sq_abs _).symm
        _ ≤ (R+2)^2 := pow_le_pow_left₀ (abs_nonneg _) ((Lbound x).trans hz.le) 2
  · intro x
    have t : Q x ≤ M*(R+2)^2/2 := by
      dsimp [Q]
      nlinarith [mul_nonneg hM (sq_nonneg (L x))]
    by_cases hQ : 0 ≤ Q x
    · exact (mul_le_of_le_one_left hQ φ.le_one).trans t
    · exact (mul_nonpos_of_nonneg_of_nonpos φ.nonneg (le_of_not_ge hQ)).trans (by positivity)
  · intro b
    have B := dirichletGraph_actual_weak_gradient b e χ χh zC (by simp)
    change (∫ x, b.val.1 x * fderiv ℝ χ x e) = -(∫ x, inner ℝ (b.val.2 x) e * χ x) at B
    obtain ⟨bz,bg⟩ := zeroDirichletGraph_zero_outside hmΩ b
    have ae₁ : ∀ᵐ x ∂ℒ, q x * b.val.1 x = M * (b.val.1 x * fderiv ℝ χ x e) := by
      apply ae_of_ae_restrict_of_ae_restrict_compl Ω
      · apply (ae_restrict_iff' hmΩ).mpr
        exact Eventually.of_forall fun x hx ↦ by rw [qeq x hx,χder x hx,mul_one]
      · filter_upwards [bz] with x h
        simp [h]
    have ae₂ : ∀ᵐ x ∂ℒ, inner ℝ (gradient w x) (b.val.2 x) =
        -(M * (inner ℝ (b.val.2 x) e * χ x)) := by
      apply ae_of_ae_restrict_of_ae_restrict_compl Ω
      · apply (ae_restrict_iff' hmΩ).mpr
        exact Eventually.of_forall fun x hx ↦ by
          have qχ : χ x = L x := (χL hx).eq_of_nhds
          rw [Gw x hx, qχ, real_inner_smul_left, real_inner_comm e]
          ring
      · filter_upwards [bg] with x h
        simp [h]
    rw [integral_congr_ae ae₂, integral_congr_ae ae₁, integral_neg, integral_const_mul,
      integral_const_mul, B, mul_neg]

theorem euclidean_weak_poisson_pointwise_bounds {Ω : Set E} {R M : ℝ}
    (hR : 0 ≤ R) (hΩ : Ω ⊆ Metric.closedBall 0 R) (hmΩ : MeasurableSet Ω)
    (hd : 0 < d) (hM : 0 ≤ M)
    {F : U} (hF : ∀ᵐ x ∂ℒ, 0 ≤ F x)
    (hFM : ∀ᵐ x ∂((ℒ).restrict Ω), F x ≤ M)
    (a : zeroDirichletGraph Ω)
    (ha : ∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) =
      ∫ x : E, F x * b.val.1 x) :
    ∀ᵐ x ∂ℒ, 0 ≤ a.val.1 x ∧ a.val.1 x ≤ M*(R+2)^2/2 := by
  obtain ⟨w,hw,wc,wp,wB,q,mq,hq,pair⟩ := poisson_enclosing_barrier hR hΩ hmΩ hd hM
  have sub : ∀ b : zeroDirichletGraph Ω, (∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x) →
      (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) ≤
      ∫ x : E, inner ℝ (gradient w x) (b.val.2 x) := by
    intro b hb
    rw [ha b, pair b]
    have iF := L2.integrable_inner (𝕜 := ℝ) F b.val.1
    have iq := L2.integrable_inner (𝕜 := ℝ) (mq.toLp q) b.val.1
    apply integral_mono_ae
    · simpa [RCLike.inner_apply,mul_comm] using iF
    · apply iq.congr
      filter_upwards [mq.coeFn_toLp] with x hx
      simp [RCLike.inner_apply,hx,mul_comm]
    · apply ae_of_ae_restrict_of_ae_restrict_compl Ω
      · filter_upwards [hFM, ae_restrict_mem hmΩ, ae_mono Measure.restrict_le_self hb] with x h hx hb
        rw [hq x hx]
        exact mul_le_mul_of_nonneg_right h hb
      · filter_upwards [(zeroDirichletGraph_zero_outside hmΩ b).1] with x h
        simp [h]
  have H := dirichlet_smooth_barrier_comparison hR hΩ hd a w hw wc wp sub
  exact (euclidean_weak_poisson_nonnegative hR hΩ hd hF a ha).and (H.mono fun x hx ↦ hx.trans (wB x))

#print axioms poisson_enclosing_barrier
#print axioms euclidean_weak_poisson_pointwise_bounds
end
end WassersteinHarmonicMapUniqueness
