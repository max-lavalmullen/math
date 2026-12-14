import MathProofs.SequentialLongHighStateW44BatchW49P400to403
import MathProofs.SequentialLongHighStateW44BatchW49P404to407
import MathProofs.SequentialLongHighStateW44BatchW49P408to411
import MathProofs.SequentialLongHighStateW44BatchW49P412to415
import MathProofs.SequentialLongHighStateW44BatchW49P416to419

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel20
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨20,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P400.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P401.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P402.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P403.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P404.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P405.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P406.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P407.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P408.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P409.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P410.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P411.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P412.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P413.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P414.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P415.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P416.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P417.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P418.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P419.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel20
