import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinSobolevGraphDensity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Actual zero-Dirichlet energy space: its closure elements carry a
distributional gradient, and the weak Poisson problem is uniquely solvable
with precisely the squared-gradient form used by the entropy comparison. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem dirichletGraph_actual_weak_gradient {Ω : Set E} (a : zeroDirichletGraph Ω) :
    globalWeakGradient (fun x ↦ a.val.1 x) (fun x ↦ a.val.2 x) := by
  intro z ψ hψ hcψ _
  let Dψ : E → ℝ := fun x ↦ fderiv ℝ ψ x z
  let Zψ : E → E := fun x ↦ ψ x • z
  have mdψ : MemLp Dψ 2 ℒ :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcψ.fderiv_apply ℝ z)
  have mzψ : MemLp Zψ 2 ℒ :=
    (hψ.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (hcψ.comp_left (g := fun r : ℝ ↦ r • z) (zero_smul _ _))
  let J : U × V → ℝ := fun u ↦ inner ℝ u.1 (mdψ.toLp Dψ) + inner ℝ u.2 (mzψ.toLp Zψ)
  have cj : Continuous J := (continuous_fst.inner continuous_const).add
    (continuous_snd.inner continuous_const)
  have read (u : U × V) :
      J u = (∫ x, u.1 x * Dψ x) + ∫ x, inner ℝ (u.2 x) z * ψ x := by
    unfold J
    rw [L2.inner_def, L2.inner_def]
    congr 1
    · apply integral_congr_ae
      filter_upwards [mdψ.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply]
      simp [mul_comm]
    · apply integral_congr_ae
      filter_upwards [mzψ.coeFn_toLp] with x hx
      rw [hx, inner_smul_right]
      simp [Zψ, mul_comm]
  have vanish : (smoothScalarGradientGraph Ω : Set (U × V)) ⊆ {u | J u = 0} := by
    rintro u ⟨f,hf,hcf,_,rfl⟩
    change J _ = 0
    rw [read]
    have aF : Integrable (fun x ↦ fderiv ℝ f x z * ψ x) ℒ :=
      (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hψ.continuous)
        |>.integrable_of_hasCompactSupport hcψ.mul_left
    have aG : Integrable (fun x ↦ f x * Dψ x) ℒ :=
      (hf.continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport hcf.mul_right
    have aH : Integrable (fun x ↦ f x * ψ x) ℒ :=
      (hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hcf.mul_right
    have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable aF aG aH
      (hf.differentiable (by simp)) (hψ.differentiable (by simp))
    have h₁ : (∫ x, (smooth_test_l2 hf hcf).toLp f x * Dψ x) = ∫ x, f x * Dψ x := by
      apply integral_congr_ae
      filter_upwards [(smooth_test_l2 hf hcf).coeFn_toLp] with x hx
      rw [hx]
    have h₂ : (∫ x, inner ℝ ((smooth_gradient_l2 hf hcf).toLp (gradient f) x) z * ψ x) =
        ∫ x, fderiv ℝ f x z * ψ x := by
      apply integral_congr_ae
      filter_upwards [(smooth_gradient_l2 hf hcf).coeFn_toLp] with x hx
      rw [hx, gradient_inner_eq_fderiv]
    change (_ + _) = 0
    change (∫ x, f x * Dψ x) = -(∫ x, fderiv ℝ f x z * ψ x) at ibp
    rw [h₁,h₂,ibp,neg_add_cancel]
  have eq : J a.val = 0 := closure_minimal vanish (isClosed_eq cj continuous_const) a.property
  rw [read] at eq
  change (∫ x, a.val.1 x * Dψ x) = -(∫ x, inner ℝ (a.val.2 x) z * ψ x)
  linarith

theorem euclidean_weak_poisson_exists_unique {Ω : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d) (F : U) :
    ∃! a : zeroDirichletGraph Ω, ∀ b : zeroDirichletGraph Ω,
      (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) = ∫ x : E, F x * b.val.1 x := by
  let W := zeroDirichletGraph Ω
  let f : W →L[ℝ] U := (ContinuousLinearMap.fst ℝ U V).comp W.subtypeL
  let B : W →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ U F).comp f
  have hT : 1 ≤ 2*R+1 := by linarith
  have eq (a b : W) :
      (inner ℝ a.val.2 b.val.2 = B b) ↔
      ((∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) = ∫ x : E, F x * b.val.1 x) := by
    change (inner ℝ a.val.2 b.val.2 = inner ℝ F b.val.1) ↔ _
    simp [L2.inner_def, RCLike.inner_apply, mul_comm]
  obtain ⟨a,ha,hu⟩ := scalar_graph_weak_poisson W (zeroDirichletGraph_closed Ω) hT
    (zeroDirichletGraph_poincare hR hΩ hd) B
  exact ⟨a, (fun b ↦ (eq a b).1 (ha b)), (fun c hc ↦ hu c (fun b ↦ (eq c b).2 (hc b)))⟩

theorem euclidean_harmonic_correction {Ω : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d) (G : V) :
    ∃ a : zeroDirichletGraph Ω,
      (∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ ((G+a.val.2) x) (b.val.2 x)) = 0) ∧
      (∀ b : zeroDirichletGraph Ω, ‖G+b.val.2‖^2 = ‖G+a.val.2‖^2 + ‖b.val.2-a.val.2‖^2) := by
  have hT : 1 ≤ 2*R+1 := by linarith
  obtain ⟨a,ha,hb⟩ := scalar_graph_harmonic_correction (zeroDirichletGraph Ω)
    (zeroDirichletGraph_closed Ω) hT (zeroDirichletGraph_poincare hR hΩ hd) G
  exact ⟨a, (fun b ↦ by simpa only [L2.inner_def] using ha b), hb⟩

theorem euclidean_weak_poisson_harmonic_pairing {Ω : Set E}
    (F : U) (G : V) (ξ a : zeroDirichletGraph Ω)
    (hξ : ∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (ξ.val.2 x) (b.val.2 x)) =
      ∫ x : E, F x * b.val.1 x)
    (ha : ∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ ((G+a.val.2) x) (b.val.2 x)) = 0)
    (ell : ℝ) :
    (∫ x : E, inner ℝ ((ell • ξ.val.2) x) (G x)) =
      -(ell * ∫ x : E, F x * a.val.1 x) := by
  have o := ha ξ
  rw [← L2.inner_def, real_inner_comm, inner_add_right] at o
  have h := hξ a
  rw [← L2.inner_def] at h
  rw [← L2.inner_def, real_inner_smul_left]
  rw [eq_neg_of_add_eq_zero_left o, h]
  ring

#print axioms dirichletGraph_actual_weak_gradient
#print axioms euclidean_weak_poisson_exists_unique
#print axioms euclidean_harmonic_correction
#print axioms euclidean_weak_poisson_harmonic_pairing
end
end WassersteinHarmonicMapUniqueness
