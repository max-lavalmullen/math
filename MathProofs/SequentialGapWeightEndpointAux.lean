import MathProofs.SequentialDyadicGapShortAggregate
import MathProofs.SequentialDyadicGapWeightGrid
import MathProofs.SequentialGaussianWeightProfile

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section
set_option maxHeartbeats 35000000
set_option maxRecDepth 40000

theorem first_endpoint_gap_upper_of_rows
    (checkedRows : ∀ (j : Fin 16) (a : Fin 20),
      GapShortLiterals.lookup.row GapShortLiterals.C (j,offsetDecode a) (quadNodes 16) =
        GapShortLiterals.get GapShortLiterals.rowLiterals j a) :
    J (2211/1000) (2211/1000) (4787015/10000000) -
      J 0 (2211/1000) (4787015/10000000) < (904:ℝ)/10^10 := by
  let b := (2211:ℝ)/1000
  let w := (4787015:ℝ)/10000000
  have hB : GapShortLiterals.B.Holds b := by
    simpa [GapShortLiterals.B,b] using holds_ratio 2211 1000 (by norm_num)
  have hW : GapShortLiterals.W.Holds w := by
    simpa [GapShortLiterals.W,w] using holds_ratio 4787015 10000000 (by norm_num)
  have hb : b ∈ Icc 0 (9/4) := by norm_num [b]
  have hw : w ∈ Ioo 0 1 := by norm_num [w]
  have hw₀ : 10/21 ≤ w := by norm_num [w]
  have hC : GapShortLiterals.C.Holds ((1-w)/w) := gapRho_sound hW (by decide)
  have hR := GapShortLiterals.lookup.rect_sound (GapShortLiterals.lookup_valid hB hW) hC hb.1 hw
  rw [GapShortLiterals.rectangle_of_checkedRows checkedRows] at hR
  have hE := (abs_le.mp (shortGapRule_full_error hb hw hw₀)).2
  have hUpper : GapShortLiterals.certifiedRectangle.upper + (6:ℝ)/10^9 + (6:ℝ)*36/10^13 < (904:ℝ)/10^10 := by
    norm_num [GapShortLiterals.certifiedRectangle,upper,scale]
  change J b b w - J 0 b w < (904:ℝ)/10^10
  have hR' : shortGapRule b w ≤ GapShortLiterals.certifiedRectangle.upper := hR.2
  have hF : J b b w - J 0 b w ≤ shortGapRule b w + ((6:ℝ)/10^9+(6:ℝ)*36/10^13) := by
    simpa only [add_comm] using sub_le_iff_le_add.mp hE
  exact (hF.trans (add_le_add_right hR' _)).trans_lt (by simpa only [add_assoc] using hUpper)

/-- At the left endpoint only one narrow gap needs high-order quadrature,
once a common weight secant of size .11 is certified on the small window. -/
theorem first_weight_bracket_of_left_point_and_secant
    (hLow : 0 < contactDifference (2211/1000) (4787015/10000000))
    (hUpper : contactDifference (2211/1000) (4787015/10000000) < (904:ℝ)/10^10)
    (hSec : contactDifference (2211/1000) (4787024/10000000) -
      contactDifference (2211/1000) (4787015/10000000) ≤
      -(((4787024:ℝ)/10000000)-(4787015/10000000))*(11/100)) :
    equalizerWeight ⟨2211/1000,by norm_num⟩ ∈ Ioo ((4787015:ℝ)/10000000) (4787024/10000000) := by
  apply equalizerWeight_between
  · norm_num
  · norm_num
  · exact hLow
  · change contactDifference (2211/1000) (4787024/10000000) < 0
    norm_num at hSec hUpper ⊢
    linarith only [hSec,hUpper]

#print axioms first_endpoint_gap_upper_of_rows
#print axioms first_weight_bracket_of_left_point_and_secant
end
end MathProofs.SequentialRobustLearning
