import MathProofs.SequentialLongHighStateW44BatchW49P340to343
import MathProofs.SequentialLongHighStateW44BatchW49P344to347
import MathProofs.SequentialLongHighStateW44BatchW49P348to351
import MathProofs.SequentialLongHighStateW44BatchW49P352to355
import MathProofs.SequentialLongHighStateW44BatchW49P356to359

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel17
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨17,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P340.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P341.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P342.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P343.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P344.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P345.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P346.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P347.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P348.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P349.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P350.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P351.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P352.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P353.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P354.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P355.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P356.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P357.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P358.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P359.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel17
