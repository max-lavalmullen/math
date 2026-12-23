import MathProofs.WassersteinEVIEntropyLimsup
import MathProofs.WassersteinLocalHarmonicPairing

/-! The actual weak Poisson pairing in the entropy comparison: the
scalar cross term becomes the nonnegative-test integral in the paper. -/
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 600000 in
theorem weak_poisson_lift_energy_inequality {Ω : Set E} (hΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    {b : E → ℝ} {H : E → E} (mb : MemLp b 2 ℒ) (mH : MemLp H 2 ℒ)
    (ag : ∀ z : E, weakDirectionalDerivative ℒ Ω z b (directionGrad H z))
    (F : Lp ℝ 2 ℒ) (ξ : zeroDirichletGraph Ω)
    (hξ : ∀ a : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (ξ.val.2 x) (a.val.2 x)) =
      ∫ x : E, F x * a.val.1 x)
    {ell En Ew : ℝ}
    (cross : En + (∫ x in Ω, inner ℝ ((ell • ξ.val.2) x) (H x)) ≤ Ew) :
    ∃ (u : zeroDirichletGraph (Set.univ : Set E)) (a : zeroDirichletGraph Ω),
      let v := ambientCorrectedLift u a
      (∀ᵐ x ∂(ℒ).restrict Ω, u.val.1 x = b x) ∧
      (∀ᵐ x ∂(ℒ).restrict Ω, u.val.2 x = H x) ∧
      (∀ c : zeroDirichletGraph Ω, (∫ x in Ω, inner ℝ (v.val.2 x) (c.val.2 x)) = 0) ∧
      En + ell * (∫ x in Ω, F x * (b x-v.val.1 x)) ≤ Ew := by
  obtain ⟨u,ef,eg⟩ := bounded_lipschitz_global_weak_extension hΩ bΩ ch mb mH ag
  obtain ⟨a,harm,eq⟩ := euclidean_local_harmonic_lift_pairing hR sub hΩ.measurableSet
    (Nat.succ_pos d) F ξ u hξ
  refine ⟨u,a,ef,eg,harm,?_⟩
  have h₁ : (∫ x in Ω, inner ℝ ((ell • ξ.val.2) x) (H x)) =
      ∫ x in Ω, inner ℝ ((ell • ξ.val.2) x) (u.val.2 x) := by
    apply integral_congr_ae
    filter_upwards [eg] with x hx
    rw [hx]
  have h₂ : (∫ x in Ω, F x * (u.val.1 x-(ambientCorrectedLift u a).val.1 x)) =
      ∫ x in Ω, F x * (b x-(ambientCorrectedLift u a).val.1 x) := by
    apply integral_congr_ae
    filter_upwards [ef] with x hx
    rw [hx]
  rw [h₁,eq ell,h₂] at cross
  exact cross

#print axioms weak_poisson_lift_energy_inequality
end
end WassersteinHarmonicMapUniqueness
