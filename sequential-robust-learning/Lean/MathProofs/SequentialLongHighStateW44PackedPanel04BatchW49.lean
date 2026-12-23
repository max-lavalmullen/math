import MathProofs.SequentialLongHighStateW44BatchW49P080to083
import MathProofs.SequentialLongHighStateW44BatchW49P084to087
import MathProofs.SequentialLongHighStateW44BatchW49P088to091
import MathProofs.SequentialLongHighStateW44BatchW49P092to095
import MathProofs.SequentialLongHighStateW44BatchW49P096to099

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel04
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨4,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P080.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P081.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P082.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P083.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P084.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P085.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P086.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P087.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P088.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P089.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P090.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P091.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P092.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P093.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P094.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P095.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P096.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P097.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P098.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P099.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel04
