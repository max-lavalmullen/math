import MathProofs.WassersteinEntropyPoissonTest
import MathProofs.WassersteinBoundedTimeRepresentative

/-! The time perturbation in the manuscript is the bounded Borel
version of the actual weak zero-Dirichlet Poisson solution. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem scaled_poisson_time_same_representative {Ω : Set E} (ξ : zeroDirichletGraph Ω)
    {φ₀ : E → ℝ} (mφ : Measurable φ₀) (iφ : MemLp φ₀ 2 ℒ)
    (eφ : φ₀ =ᵐ[ℒ] (⇑ξ.val.1)) {C ell : ℝ} (l0 : 0 ≤ ell)
    (bφ : ∀ x, 0 ≤ φ₀ x ∧ ‖φ₀ x‖ ≤ C) :
    let φ := fun x ↦ ell*φ₀ x
    Measurable φ ∧ MemLp φ 2 ℒ ∧ φ =ᵐ[ℒ] (⇑((ell • ξ).val.1)) ∧
    (∀ x, 0 ≤ φ x ∧ ‖φ x‖ ≤ ell*C) ∧
    ∀ z : E, weakDirectionalDerivative ℒ Ω z φ (directionGrad ((ell • ξ).val.2) z) := by
  have h : (fun x ↦ ell*φ₀ x) =ᵐ[ℒ] (⇑((ell • ξ).val.1)) := by
    filter_upwards [eφ,Lp.coeFn_smul ell ξ.val.1] with x a b
    change ell*φ₀ x = (ell • ξ.val.1) x
    rw [a,b,Pi.smul_apply,smul_eq_mul]
  refine ⟨mφ.const_mul _,iφ.const_mul _,h,?_,?_⟩
  · intro x
    refine ⟨mul_nonneg l0 (bφ x).1,?_⟩
    rw [norm_mul,Real.norm_of_nonneg l0]
    exact mul_le_mul_of_nonneg_left (bφ x).2 l0
  · intro z a ma ca sa
    rw [integral_congr_ae (h.mono (fun x e ↦ congrArg (fun w ↦ w*fderiv ℝ a x z) e))]
    exact dirichletGraph_actual_weak_gradient (ell • ξ) z a ma ca (subset_univ _)

theorem bounded_poisson_test_time {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (r0 : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    {ψ : E → ℝ} (ms : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ)
    (ps : ∀ x, 0 ≤ ψ x) :
    ∃ (F : Lp ℝ 2 ℒ) (ξ : zeroDirichletGraph Ω) (C : ℝ),
      (⇑F) =ᵐ[ℒ] ψ ∧ 0 ≤ C ∧
      (∀ a : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (ξ.val.2 x) (a.val.2 x)) =
        ∫ x : E, F x * a.val.1 x) ∧
      ∀ ell ≥ (0:ℝ), ∃ φ : E → ℝ,
        Measurable φ ∧ MemLp φ 2 ℒ ∧ φ =ᵐ[ℒ] (⇑((ell • ξ).val.1)) ∧
        (∀ x, 0 ≤ φ x ∧ ‖φ x‖ ≤ ell*C) ∧
        (∀ z : E, weakDirectionalDerivative ℒ Ω z φ (directionGrad ((ell • ξ).val.2) z)) := by
  obtain ⟨ξ,⟨hξ,C,c0,bc⟩,_⟩ :=
    entropy_poisson_smooth_test r0 sub oΩ.measurableSet (Nat.succ_pos d) ψ ms cp ps
  let m := smooth_test_l2 ms cp
  let F := m.toLp ψ
  have ea : (⇑F) =ᵐ[ℒ] ψ := m.coeFn_toLp
  refine ⟨F,ξ,C,ea,c0,?_,?_⟩
  · intro a
    exact (hξ a).trans (integral_congr_ae (ea.mono (fun x e ↦ congrArg (· * a.val.1 x) e))).symm
  intro ell l0
  have hs : ∀ᵐ x ∂ℒ, 0 ≤ (ell • ξ).val.1 x ∧ (ell • ξ).val.1 x ≤ ell*C := by
    filter_upwards [bc,Lp.coeFn_smul ell ξ.val.1] with x hx h
    change 0 ≤ (ell • ξ.val.1) x ∧ (ell • ξ.val.1) x ≤ ell*C
    rw [h,Pi.smul_apply,smul_eq_mul]
    exact ⟨mul_nonneg l0 hx.1,mul_le_mul_of_nonneg_left hx.2 l0⟩
  apply nonnegative_time_borel_version (mul_nonneg l0 c0) (Lp.memLp (ell • ξ).val.1) hs
  intro z a ma ca sa
  exact dirichletGraph_actual_weak_gradient (ell • ξ) z a ma ca (subset_univ _)

#print axioms scaled_poisson_time_same_representative
#print axioms bounded_poisson_test_time
end
end WassersteinHarmonicMapUniqueness
