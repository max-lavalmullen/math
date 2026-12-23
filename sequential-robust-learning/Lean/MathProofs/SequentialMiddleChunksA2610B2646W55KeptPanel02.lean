import MathProofs.SequentialMiddleChunksA2610B2646W55Data
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows040to043
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows044to047
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows048to051
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows052to055

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open DyadicBox
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel02 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨2,by decide⟩,k,t) j = true) :
    KeptChunk (⟨2,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P040.row j h
  · exact P041.row j h
  · exact P042.row j h
  · exact P043.row j h
  · exact P044.row j h
  · exact P045.row j h
  · exact P046.row j h
  · exact P047.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P049.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P051.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P053.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P055.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
#print axioms keptPanel02
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
