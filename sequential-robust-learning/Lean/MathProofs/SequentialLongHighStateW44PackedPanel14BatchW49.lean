import MathProofs.SequentialLongHighStateW44BatchW49P280to283
import MathProofs.SequentialLongHighStateW44BatchW49P284to287
import MathProofs.SequentialLongHighStateW44BatchW49P288to291
import MathProofs.SequentialLongHighStateW44BatchW49P292to295
import MathProofs.SequentialLongHighStateW44BatchW49P296to299

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel14
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨14,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P280.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P281.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P282.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P283.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P284.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P285.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P286.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P287.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P288.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P289.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P290.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P291.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P292.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P293.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P294.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P295.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P296.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P297.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P298.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P299.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel14
