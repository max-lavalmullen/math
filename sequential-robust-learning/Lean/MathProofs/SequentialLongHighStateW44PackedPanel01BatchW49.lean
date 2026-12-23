import MathProofs.SequentialLongHighStateW44BatchW49P020to023
import MathProofs.SequentialLongHighStateW44BatchW49P024to027
import MathProofs.SequentialLongHighStateW44BatchW49P028to031
import MathProofs.SequentialLongHighStateW44BatchW49P032to035
import MathProofs.SequentialLongHighStateW44BatchW49P036to039

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel01
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨1,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P020.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P021.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P022.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P023.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P024.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P025.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P026.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P027.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P028.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P029.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P030.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P031.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P032.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P033.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P034.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P035.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P036.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P037.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P038.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P039.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel01
