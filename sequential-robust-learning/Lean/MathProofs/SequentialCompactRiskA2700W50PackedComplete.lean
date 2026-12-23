import MathProofs.SequentialCompactRiskA2700W50PackedPanel00BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel01BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel02BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel03BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel04BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel05BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel06BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel07BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel08BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel09BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel10BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel11BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel12BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel13BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel14BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel15BatchW49
import MathProofs.SequentialCompactRiskA2700W50PackedPanel16BatchW49

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem all_rows_checked (p : CompactRiskTimeW50) : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  rcases p with ⟨j,k,t⟩
  fin_cases j
  · exact Panel00.checked k t
  · exact Panel01.checked k t
  · exact Panel02.checked k t
  · exact Panel03.checked k t
  · exact Panel04.checked k t
  · exact Panel05.checked k t
  · exact Panel06.checked k t
  · exact Panel07.checked k t
  · exact Panel08.checked k t
  · exact Panel09.checked k t
  · exact Panel10.checked k t
  · exact Panel11.checked k t
  · exact Panel12.checked k t
  · exact Panel13.checked k t
  · exact Panel14.checked k t
  · exact Panel15.checked k t
  · exact Panel16.checked k t

theorem complete_original_bound {b w : ℝ}
    (hb : b ∈ Icc (2211/1000 : ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000 : ℝ) (47877/100000)) :
    J (2700/1000) b w < (27689:ℝ)/10^6 :=
  anchor_from_rows hb hw all_rows_checked

#print axioms complete_original_bound
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50
