import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Minimal kinetic fields in a Hilbert representation: joint affine
constraints yield an exact Pythagorean gap and an attained unique minimum.
In applications the constraints are the weak tests on the phase-space L²
space; identifying those tests with continuous functionals is separate. -/
open Set
open scoped RealInnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def affineTests (L : J → H →L[ℝ] ℝ) (b : J → ℝ) : Set H :=
  {v | ∀ j, L j v = b j}

theorem affineTests_closed (L : J → H →L[ℝ] ℝ) (b : J → ℝ) :
    IsClosed (affineTests L b) := by
  have heq : affineTests L b = ⋂ j, {v : H | L j v = b j} := by
    ext v
    simp [affineTests]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_eq (L j).continuous continuous_const

theorem affineTests_convex (L : J → H →L[ℝ] ℝ) (b : J → ℝ) :
    Convex ℝ (affineTests L b) := by
  intro u hu v hv a c _ _ hs j
  change L j (a • u + c • v) = b j
  rw [map_add,map_smul,map_smul,hu j,hv j,← add_smul,hs,one_smul]

theorem affineTests_reflect (L : J → H →L[ℝ] ℝ) (b : J → ℝ) {v w : H}
    (hv : v ∈ affineTests L b) (hw : w ∈ affineTests L b) :
    v + (v-w) ∈ affineTests L b := by
  intro j
  rw [map_add,map_sub,hv j,hw j,sub_self,add_zero]

theorem affineTests_exists_pythagorean (L : J → H →L[ℝ] ℝ) (b : J → ℝ)
    (hne : (affineTests L b).Nonempty) :
    ∃ v ∈ affineTests L b, ∀ w ∈ affineTests L b,
      ‖w‖ ^ 2 = ‖v‖ ^ 2 + ‖w-v‖ ^ 2 := by
  let C := affineTests L b
  have hc : Convex ℝ C := affineTests_convex L b
  obtain ⟨v,hv,hm⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (affineTests_closed L b).isComplete hc (0:H)
  have hor := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp hm
  refine ⟨v,hv,?_⟩
  intro w hw
  have hp := hor w hw
  have hn := hor (v + (v - w)) (affineTests_reflect L b hv hw)
  simp only [zero_sub,inner_neg_left] at hp hn
  rw [show v + (v - w) - v = -(w - v) by abel,inner_neg_right,neg_neg] at hn
  have ho : inner ℝ v (w-v) = 0 := le_antisymm hn (neg_nonpos.mp hp)
  have hh : ‖v + (w-v)‖ ^ 2 = ‖v‖ ^ 2 + ‖w-v‖ ^ 2 := by
    rw [norm_add_sq_real,ho]
    ring
  rw [show v + (w-v) = w by abel] at hh
  exact hh

theorem affineTests_unique_minimal_energy (L : J → H →L[ℝ] ℝ) (b : J → ℝ)
    (hne : (affineTests L b).Nonempty) :
    ∃! v : H, v ∈ affineTests L b ∧ ∀ w ∈ affineTests L b,
      (1/2 : ℝ) * ‖v‖ ^ 2 ≤ (1/2 : ℝ) * ‖w‖ ^ 2 := by
  obtain ⟨v,hv,hP⟩ := affineTests_exists_pythagorean L b hne
  refine ⟨v,⟨hv,?_⟩,?_⟩
  · intro w hw
    rw [hP w hw]
    linarith [sq_nonneg ‖w-v‖]
  · intro w hw
    have h := hw.2 v hv
    rw [hP w hw.1] at h
    have hzero : ‖w-v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w-v‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero hzero))

#print axioms affineTests_unique_minimal_energy
#print axioms affineTests_exists_pythagorean
end
end WassersteinHarmonicMapUniqueness
