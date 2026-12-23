import MathProofs.SequentialSlopeEntropyStripW33
import MathProofs.SequentialSlopeEntropyCutoffW33
import MathProofs.SequentialSlopeTailTenW33

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem slopeEntropy_at_ten_error {b w : ℝ} (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hw₀ : 10/21 ≤ w) :
    |b^3 * integratedSaddleJet 1 b b w -
      ∫ z in (0:ℝ)..10, slopeEntropyDensity b w 1 z| ≤ (3:ℝ)/10^8 := by
  let Q : ℝ := ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..10, realAppendixKernel 1 b b w u z
  let C : ℝ := ∫ u in (0:ℝ)..1, slopeEntropyFlux b w u 10
  let H : ℝ := ∫ z in (0:ℝ)..10, slopeEntropyDensity b w 1 z
  have hT := SlopeTailTenW33.gaussianSlope_ten_rectangle_error hb hw hw₀
  change |integratedSaddleJet 1 b b w - Q| ≤ _ at hT
  have hF : |C| ≤ (2:ℝ)/10^8 := by
    rw [←Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun u ↦ slopeEntropyFlux b w u 10) (C := (2:ℝ)/10^8) (fun u hu ↦ by
        rw [uIoc_of_le zero_le_one] at hu
        simpa only [Real.norm_eq_abs] using SlopeEntropyCutoffW33.slopeEntropyFlux_at_ten hb hw ⟨hu.1.le,hu.2⟩)
    simpa [C] using h
  have hEq : b^3*Q = H + C := slopeEntropy_strip_identity hw (by norm_num)
  have hS : b^3 ≤ (9/4:ℝ)^3 := pow_le_pow_left₀ hb.1 hb.2 3
  change |b^3*integratedSaddleJet 1 b b w - H| ≤ _
  rw [show b^3*integratedSaddleJet 1 b b w-H = b^3*(integratedSaddleJet 1 b b w-Q)+C by
    linarith only [hEq,show b^3*(integratedSaddleJet 1 b b w-Q) =
      b^3*integratedSaddleJet 1 b b w-b^3*Q by ring]]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg hb.1 _)]
  have ht := mul_le_mul hS hT (abs_nonneg _) (by norm_num)
  linarith only [ht,hF]

#print axioms slopeEntropy_at_ten_error
end
end MathProofs.SequentialRobustLearning
