import MathProofs.WassersteinHarmonicLiftTrace
import MathProofs.WassersteinEuclideanWeakPoisson

/-! The exact weak Poisson pairing on the source, with a genuine
ambient weak harmonic lift. No representation by harmonic measure
is assumed or concluded here. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem euclidean_local_harmonic_lift_pairing {Ω : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : Ω ⊆ Metric.closedBall 0 R) (mΩ : MeasurableSet Ω) (hd : 0 < d)
    (F : U) (ξ : zeroDirichletGraph Ω) (u : zeroDirichletGraph (Set.univ : Set E))
    (hξ : ∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (ξ.val.2 x) (b.val.2 x)) =
      ∫ x : E, F x * b.val.1 x) :
    ∃ a : zeroDirichletGraph Ω,
      let v := ambientCorrectedLift u a
      (∀ b : zeroDirichletGraph Ω, (∫ x in Ω, inner ℝ (v.val.2 x) (b.val.2 x)) = 0) ∧
      ∀ ell : ℝ, (∫ x in Ω, inner ℝ ((ell • ξ.val.2) x) (u.val.2 x)) =
        ell * (∫ x in Ω, F x * (u.val.1 x-v.val.1 x)) := by
  obtain ⟨a,ha,_⟩ := euclidean_harmonic_correction hR hΩ hd u.val.2
  let v := ambientCorrectedLift u a
  refine ⟨a,?_,?_⟩
  · intro b
    change (∫ x in Ω, inner ℝ ((u.val.2 + a.val.2) x) (b.val.2 x)) = 0
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
    · exact ha b
    · apply (ae_restrict_iff' mΩ.compl).mp
      exact (zeroDirichletGraph_zero_outside mΩ b).2.mono fun x hx ↦ by simp only [hx,inner_zero_right]
  · intro ell
    change (∫ x in Ω, inner ℝ ((ell • ξ.val.2) x) (u.val.2 x)) =
        ell*(∫ x in Ω, F x * (u.val.1 x-v.val.1 x))
    have h0 : ∀ᵐ x ∂ℒ, x ∉ Ω → inner ℝ ((ell • ξ.val.2) x) (u.val.2 x) = 0 := by
      apply (ae_restrict_iff' mΩ.compl).mp
      filter_upwards [(zeroDirichletGraph_zero_outside mΩ ξ).2,
        ae_mono Measure.restrict_le_self (Lp.coeFn_smul ell ξ.val.2)] with x h1 h2
      rw [h2,Pi.smul_apply,h1,smul_zero,inner_zero_left]
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero h0,euclidean_weak_poisson_harmonic_pairing F u.val.2 ξ a hξ ha ell]
    have hA : ∀ᵐ x ∂ℒ, x ∉ Ω → F x * a.val.1 x = 0 := by
      apply (ae_restrict_iff' mΩ.compl).mp
      exact (zeroDirichletGraph_zero_outside mΩ a).1.mono fun _ h ↦ by simp only [h,mul_zero]
    have hE : (∫ x in Ω, F x * (u.val.1 x-v.val.1 x)) =
        -(∫ x : E, F x * a.val.1 x) := by
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hA,← integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_le_self (s := Ω)) (Lp.coeFn_add u.val.1 a.val.1)] with x h
      change F x * (u.val.1 x - (u.val.1 + a.val.1) x) = -(F x*a.val.1 x)
      rw [h,Pi.add_apply]
      ring
    rw [hE]
    ring

#print axioms euclidean_local_harmonic_lift_pairing
end
end WassersteinHarmonicMapUniqueness
