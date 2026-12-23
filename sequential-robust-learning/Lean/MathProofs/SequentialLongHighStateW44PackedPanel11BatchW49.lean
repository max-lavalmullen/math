import MathProofs.SequentialLongHighStateW44BatchW49P220to223
import MathProofs.SequentialLongHighStateW44BatchW49P224to227
import MathProofs.SequentialLongHighStateW44BatchW49P228to231
import MathProofs.SequentialLongHighStateW44BatchW49P232to235
import MathProofs.SequentialLongHighStateW44BatchW49P236to239

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel11
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨11,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P220.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P221.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P222.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P223.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P224.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P225.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P226.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P227.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P228.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P229.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P230.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P231.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P232.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P233.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P234.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P235.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P236.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P237.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P238.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P239.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel11
