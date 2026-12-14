import MathProofs.SequentialGaussianRootUniqueness
import MathProofs.SequentialGaussianWeightProfile
import MathProofs.SequentialGaussianMonotoneShoulders

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

/-- Finite certificate reduction for the unique root in a prescribed box.
The two wide signs are only used to bound the equalizer weights; the
two endpoint slope tests are directly stated at the equalizers. -/
theorem gaussian_root_box_of_signs_and_uniform_shape {lo hi l r : ℝ}
    (hlo : 0 < lo) (hhi : 0 < hi) (hle : lo ≤ hi)
    (hl : l ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1)
    (hwide₀ : ∀ b ∈ Icc lo hi, 0 < contactDifference b l)
    (hwide₁ : ∀ b ∈ Icc lo hi, contactDifference b r < 0)
    (hs₀ : 0 < contactSlope ⟨lo,hlo⟩) (hs₁ : contactSlope ⟨hi,hhi⟩ < 0)
    (hshape : ∀ b ∈ Ioo lo hi, ∀ w ∈ Ioo l r, rootEquations b w →
      ∀ a ≥ 0, a ≠ 0 → a ≠ b → J a b w < J 0 b w) :
    ∃ b ∈ Ioo lo hi, ∃ w ∈ Ioo l r, rootEquations b w ∧
      ∀ b' w' : ℝ, b' ∈ Ioo lo hi → w' ∈ Ioo l r → rootEquations b' w' →
        b'=b ∧ w'=w := by
  obtain ⟨b,hb,w,hw,he⟩ := stationary_equalizer_exists hlo hhi hle hs₀ hs₁
  have hp := hlo.trans hb.1
  let x : Ioi (0:ℝ) := ⟨b,hp⟩
  have hspec := equalizerWeight_spec x
  have hwEq : w = equalizerWeight x :=
    gaussian_contactEqualizer_unique hp hw hspec.1 he.1 (sub_eq_zero.mp hspec.2)
  have hb' : b ∈ Icc lo hi := ⟨hb.1.le,hb.2.le⟩
  have hn : w ∈ Ioo l r := by
    rw [hwEq]
    exact equalizerWeight_between x hl hr (hwide₀ b hb') (hwide₁ b hb')
  refine ⟨b,hb,w,hn,he,?_⟩
  intro b' w' hb' hw' hroot'
  exact gaussian_roots_unique_of_uniform_shape
    (fun _ hx ↦ hlo.trans hx.1) (fun _ hx ↦ ⟨hl.1.trans hx.1,hx.2.trans hr.2⟩)
    hshape hb hn hb' hw' he hroot'

#print axioms gaussian_root_box_of_signs_and_uniform_shape
end
end MathProofs.SequentialRobustLearning

