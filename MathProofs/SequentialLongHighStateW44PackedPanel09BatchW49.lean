import MathProofs.SequentialLongHighStateW44BatchW49P180to183
import MathProofs.SequentialLongHighStateW44BatchW49P184to187
import MathProofs.SequentialLongHighStateW44BatchW49P188to191
import MathProofs.SequentialLongHighStateW44BatchW49P192to195
import MathProofs.SequentialLongHighStateW44BatchW49P196to199

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel09
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨9,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P180.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P181.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P182.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P183.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P184.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P185.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P186.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P187.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P188.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P189.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P190.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P191.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P192.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P193.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P194.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P195.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P196.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P197.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P198.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P199.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel09
