import MathProofs.SequentialMiddleChunksA2505B2563W55Data
import MathProofs.SequentialMiddleChunksA2505B2563W55Rows060to063
import MathProofs.SequentialMiddleChunksA2505B2563W55Rows064to067
import MathProofs.SequentialMiddleChunksA2505B2563W55Rows068to071

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open DyadicBox
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel03 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨3,by decide⟩,k,t) j = true) :
    KeptChunk (⟨3,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P060.row j h
  · exact P061.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P063.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P065.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P067.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P069.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P071.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
#print axioms keptPanel03
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
