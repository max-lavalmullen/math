import MathProofs.SequentialLongHighStateW44BatchW49P160to163
import MathProofs.SequentialLongHighStateW44BatchW49P164to167
import MathProofs.SequentialLongHighStateW44BatchW49P168to171
import MathProofs.SequentialLongHighStateW44BatchW49P172to175
import MathProofs.SequentialLongHighStateW44BatchW49P176to179

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel08
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨8,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P160.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P161.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P162.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P163.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P164.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P165.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P166.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P167.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P168.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P169.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P170.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P171.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P172.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P173.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P174.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P175.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P176.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P177.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P178.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P179.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel08
