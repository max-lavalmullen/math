import MathProofs.SequentialLongHighStateW44BatchW49P380to383
import MathProofs.SequentialLongHighStateW44BatchW49P384to387
import MathProofs.SequentialLongHighStateW44BatchW49P388to391
import MathProofs.SequentialLongHighStateW44BatchW49P392to395
import MathProofs.SequentialLongHighStateW44BatchW49P396to399

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel19
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨19,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P380.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P381.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P382.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P383.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P384.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P385.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P386.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P387.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P388.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P389.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P390.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P391.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P392.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P393.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P394.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P395.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P396.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P397.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P398.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P399.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel19
