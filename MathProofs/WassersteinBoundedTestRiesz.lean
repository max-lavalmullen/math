import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.LinearAlgebra.Isomorphisms

/-! A bounded functional specified on raw tests descends to their Hilbert
space classes and has a representing vector, with no density assumption. -/
noncomputable section
open scoped InnerProductSpace
namespace WassersteinHarmonicMapUniqueness

theorem bounded_test_riesz {T H : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : T →ₗ[ℝ] H) (F : T →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, ‖F t‖ ≤ C * ‖J t‖) :
    ∃ g : H, ‖g‖ ≤ C ∧ ∀ t, ⟪g, J t⟫_ℝ = F t := by
  have hk : (LinearMap.ker J) ≤ (LinearMap.ker F) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp (le_antisymm (by simpa [hx] using h x) (norm_nonneg _))
  let A : (LinearMap.range J) →ₗ[ℝ] ℝ :=
    ((LinearMap.ker J).liftQ F hk).comp J.quotKerEquivRange.symm.toLinearMap
  have eval (x : T) : A (J.rangeRestrict x) = F x := by
    change (LinearMap.ker J).liftQ F hk (J.quotKerEquivRange.symm (J.rangeRestrict x)) = F x
    rw [show J.rangeRestrict x = ⟨J x, LinearMap.mem_range_self J x⟩ from rfl,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have bd (v : (LinearMap.range J)) : ‖A v‖ ≤ C * ‖v‖ := by
    obtain ⟨x,hx⟩ := v.property
    have e : J.rangeRestrict x = v := Subtype.ext hx
    rw [← e, eval]
    exact h x
  let B := A.mkContinuous C bd
  obtain ⟨L,hL,hn⟩ := Real.exists_extension_norm_eq (LinearMap.range J) B
  refine ⟨(InnerProductSpace.toDual ℝ H).symm L, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact A.mkContinuous_norm_le hC bd
  · intro t
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hL (J.rangeRestrict t)).trans (eval t)

#print axioms bounded_test_riesz
end WassersteinHarmonicMapUniqueness
