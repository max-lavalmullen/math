import MathProofs.SequentialLongHighStateW44BatchW49P100to103
import MathProofs.SequentialLongHighStateW44BatchW49P104to107
import MathProofs.SequentialLongHighStateW44BatchW49P108to111
import MathProofs.SequentialLongHighStateW44BatchW49P112to115
import MathProofs.SequentialLongHighStateW44BatchW49P116to119

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel05
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨5,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P100.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P101.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P102.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P103.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P104.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P105.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P106.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P107.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P108.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P109.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P110.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P111.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P112.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P113.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P114.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P115.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P116.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P117.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P118.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P119.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel05
