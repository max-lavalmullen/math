import MathProofs.SequentialDyadicGapShortLiteralValid
import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open Set DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
def certifiedRectangle : DyadicBox :=
  ⟨28680513729756190647919466926770,28680515478955794315972921671791⟩

private theorem sum_checked :
    addBoxes (fun p : GapShortTimeNode ↦ get rowLiterals p.1 (offsetEncode p.2)) (quadNodes 16)
      = certifiedRectangle := by decide +kernel

theorem rectangle_of_checkedRows
    (checkedRows : ∀ (j : Fin 16) (a : Fin 20),
      lookup.row C (j,offsetDecode a) (quadNodes 16) = get rowLiterals j a) : lookup.rectangle C = certifiedRectangle := by
  unfold ZeroGapShortLookup.rectangle
  rw [←sum_checked]
  have h (p : GapShortTimeNode) :
      lookup.row C p (quadNodes 16) = get rowLiterals p.1 (offsetEncode p.2) := by
    rcases p with ⟨j,α⟩
    simpa only [offsetDecode_encode] using checkedRows j (offsetEncode α)
  simp_rw [h]


/-- The endpoint at b=2.211, w=.4787015 clears the paper's exact margin once
every quadrature row has independently been replayed. -/
theorem first_endpoint_gap_of_rows
    (checkedRows : ∀ (j : Fin 16) (a : Fin 20),
      lookup.row C (j,offsetDecode a) (quadNodes 16) = get rowLiterals j a) :
    (718:ℝ)/10^10 < J (2211/1000) (2211/1000) (4787015/10000000) -
      J 0 (2211/1000) (4787015/10000000) := by
  let b := (2211:ℝ)/1000
  let w := (4787015:ℝ)/10000000
  have hB : B.Holds b := by simpa [B,b] using holds_ratio 2211 1000 (by norm_num)
  have hW : W.Holds w := by simpa [W,w] using holds_ratio 4787015 10000000 (by norm_num)
  have hb : b ∈ Icc 0 (9/4) := by norm_num [b]
  have hw : w ∈ Ioo 0 1 := by norm_num [w]
  have hw₀ : 10/21 ≤ w := by norm_num [w]
  have hC : C.Holds ((1-w)/w) := gapRho_sound hW (by decide)
  have hR := lookup.rect_sound (lookup_valid hB hW) hC hb.1 hw
  rw [rectangle_of_checkedRows checkedRows] at hR
  have hE := (abs_le.mp (shortGapRule_full_error hb hw hw₀)).1
  have hLow : (718:ℝ)/10^10 < certifiedRectangle.lower - (6:ℝ)/10^9 - (6:ℝ)*36/10^13 := by
    norm_num [certifiedRectangle,lower,scale]
  change (718:ℝ)/10^10 < J b b w - J 0 b w
  calc
    _ < certifiedRectangle.lower - (6:ℝ)/10^9 - (6:ℝ)*36/10^13 := hLow
    _ ≤ shortGapRule b w - ((6:ℝ)/10^9 + (6:ℝ)*36/10^13) :=
      (sub_sub _ _ _).le.trans (sub_le_sub_right hR.1 _)
    _ ≤ _ := by linarith only [hE]

#print axioms rectangle_of_checkedRows
#print axioms first_endpoint_gap_of_rows
end MathProofs.SequentialRobustLearning.GapShortLiterals
