import MathProofs.SequentialLongHighStateW44PackedPanel00BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel01BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel02BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel03BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel04BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel05BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel06BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel07BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel08BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel09BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel10BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel11BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel12BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel13BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel14BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel15BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel16BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel17BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel18BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel19BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel20BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel21BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel22BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel23BatchW49
import MathProofs.SequentialLongHighStateW44PackedPanel24BatchW49

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44
open DyadicBox
set_option maxRecDepth 65536

theorem all_rows_checked (p : HighTimeW44) :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  rcases p with ⟨j,k,t⟩
  fin_cases j
  · exact PackedPanel00.checked k t
  · exact PackedPanel01.checked k t
  · exact PackedPanel02.checked k t
  · exact PackedPanel03.checked k t
  · exact PackedPanel04.checked k t
  · exact PackedPanel05.checked k t
  · exact PackedPanel06.checked k t
  · exact PackedPanel07.checked k t
  · exact PackedPanel08.checked k t
  · exact PackedPanel09.checked k t
  · exact PackedPanel10.checked k t
  · exact PackedPanel11.checked k t
  · exact PackedPanel12.checked k t
  · exact PackedPanel13.checked k t
  · exact PackedPanel14.checked k t
  · exact PackedPanel15.checked k t
  · exact PackedPanel16.checked k t
  · exact PackedPanel17.checked k t
  · exact PackedPanel18.checked k t
  · exact PackedPanel19.checked k t
  · exact PackedPanel20.checked k t
  · exact PackedPanel21.checked k t
  · exact PackedPanel22.checked k t
  · exact PackedPanel23.checked k t
  · exact PackedPanel24.checked k t

theorem complete_original_bound {b w : ℝ}
    (hb : b ∈ Icc (2211/1000 : ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000 : ℝ) (47877/100000)) :
    saddleStateError (11/2) b w < (246681:ℝ)/10^7 :=
  original_high_from_rows hb hw all_rows_checked
#print axioms complete_original_bound
end MathProofs.SequentialRobustLearning.LongHighStateW44
