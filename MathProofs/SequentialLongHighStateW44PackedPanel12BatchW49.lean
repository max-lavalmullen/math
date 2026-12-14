import MathProofs.SequentialLongHighStateW44BatchW49P240to243
import MathProofs.SequentialLongHighStateW44BatchW49P244to247
import MathProofs.SequentialLongHighStateW44BatchW49P248to251
import MathProofs.SequentialLongHighStateW44BatchW49P252to255
import MathProofs.SequentialLongHighStateW44BatchW49P256to259

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel12
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨12,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P240.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P241.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P242.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P243.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P244.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P245.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P246.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P247.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P248.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P249.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P250.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P251.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P252.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P253.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P254.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P255.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P256.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P257.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P258.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P259.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel12
