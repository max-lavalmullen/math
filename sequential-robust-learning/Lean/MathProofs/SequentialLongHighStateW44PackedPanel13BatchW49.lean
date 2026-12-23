import MathProofs.SequentialLongHighStateW44BatchW49P260to263
import MathProofs.SequentialLongHighStateW44BatchW49P264to267
import MathProofs.SequentialLongHighStateW44BatchW49P268to271
import MathProofs.SequentialLongHighStateW44BatchW49P272to275
import MathProofs.SequentialLongHighStateW44BatchW49P276to279

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel13
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨13,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P260.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P261.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P262.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P263.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P264.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P265.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P266.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P267.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P268.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P269.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P270.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P271.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P272.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P273.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P274.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P275.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P276.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P277.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P278.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P279.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel13
