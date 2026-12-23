import MathProofs.SequentialLongHighStateW44BatchW49P000to003
import MathProofs.SequentialLongHighStateW44BatchW49P004to007
import MathProofs.SequentialLongHighStateW44BatchW49P008to011
import MathProofs.SequentialLongHighStateW44BatchW49P012to015
import MathProofs.SequentialLongHighStateW44BatchW49P016to019

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel00
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨0,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P000.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P001.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P002.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P003.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P004.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P005.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P006.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P007.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P008.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P009.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P010.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P011.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P012.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P013.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P014.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P015.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P016.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P017.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P018.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P019.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel00
