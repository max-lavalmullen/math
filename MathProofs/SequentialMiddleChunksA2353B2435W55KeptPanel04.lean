import MathProofs.SequentialMiddleChunksA2353B2435W55Data
import MathProofs.SequentialMiddleChunksA2353B2435W55Rows080to083
import MathProofs.SequentialMiddleChunksA2353B2435W55Rows084to087
import MathProofs.SequentialMiddleChunksA2353B2435W55Rows088to091

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open DyadicBox
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel04 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨4,by decide⟩,k,t) j = true) :
    KeptChunk (⟨4,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P080.row j h
  · exact P081.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P083.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P085.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P087.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P089.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P091.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
#print axioms keptPanel04
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
