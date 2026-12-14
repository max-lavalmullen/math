import MathProofs.SequentialDyadicShortLiteralValid
import MathProofs.SequentialDyadicShortTile
import MathProofs.SequentialDyadicShortRowLiterals

namespace MathProofs.SequentialRobustLearning.ShortLiterals
open Set DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
def certifiedRectangle : DyadicBox :=
  ⟨9698394379914284133674182859866761431,9719854768922458160591300278303758087⟩

private theorem sum_checked :
    addBoxes (fun p : ShortTimeNode ↦ get rowLiterals p.1 (offsetEncode p.2)) (quadNodes 15)
      = certifiedRectangle := by decide +kernel

theorem rectangle_of_checkedRows
    (checkedRows : ∀ (j : Fin 15) (a : Fin 20),
      lookup.row (j,offsetDecode a) (quadNodes 14) = get rowLiterals j a) : lookup.rectangle = certifiedRectangle := by
  unfold ZeroShortLookup.rectangle
  rw [←sum_checked]
  have h (p : ShortTimeNode) :
      lookup.row p (quadNodes 14) = get rowLiterals p.1 (offsetEncode p.2) := by
    rcases p with ⟨j,α⟩
    simpa only [offsetDecode_encode] using checkedRows j (offsetEncode α)
  simp_rw [h]

theorem zero_trial_risk_of_checkedRows
    (checkedRows : ∀ (j : Fin 15) (a : Fin 20),
      lookup.row (j,offsetDecode a) (quadNodes 14) = get rowLiterals j a) {b w : ℝ}
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (285010:ℝ)/10^7 < J 0 b w ∧ J 0 b w < (285642:ℝ)/10^7 := by
  rcases parameterBoxes hb hw with ⟨hB,hW,hb0,hb',hw'⟩
  have h := lookup.rect_sound (lookup_valid hB hW) hb0 hw'
  rw [rectangle_of_checkedRows checkedRows] at h
  apply shortRectSign_of_enclosure hb' hw' h
  · norm_num [certifiedRectangle,lower,scale]
  · norm_num [certifiedRectangle,upper,scale]

#print axioms rectangle_of_checkedRows
#print axioms zero_trial_risk_of_checkedRows
end MathProofs.SequentialRobustLearning.ShortLiterals
