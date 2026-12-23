import MathProofs.SequentialLongHighStateW44BatchW49P300to303
import MathProofs.SequentialLongHighStateW44BatchW49P304to307
import MathProofs.SequentialLongHighStateW44BatchW49P308to311
import MathProofs.SequentialLongHighStateW44BatchW49P312to315
import MathProofs.SequentialLongHighStateW44BatchW49P316to319

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel15
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨15,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P300.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P301.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P302.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P303.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P304.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P305.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P306.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P307.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P308.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P309.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P310.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P311.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P312.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P313.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P314.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P315.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P316.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P317.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P318.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P319.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel15
