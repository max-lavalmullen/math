import MathProofs.SequentialLongHighStateW44BatchW49P060to063
import MathProofs.SequentialLongHighStateW44BatchW49P064to067
import MathProofs.SequentialLongHighStateW44BatchW49P068to071
import MathProofs.SequentialLongHighStateW44BatchW49P072to075
import MathProofs.SequentialLongHighStateW44BatchW49P076to079

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel03
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨3,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P060.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P061.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P062.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P063.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P064.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P065.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P066.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P067.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P068.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P069.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P070.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P071.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P072.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P073.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P074.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P075.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P076.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P077.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P078.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P079.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel03
