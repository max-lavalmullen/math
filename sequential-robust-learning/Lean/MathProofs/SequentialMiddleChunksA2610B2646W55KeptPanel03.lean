import MathProofs.SequentialMiddleChunksA2610B2646W55Data
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows060to063
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows064to067
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows068to071
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows072to075
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows076to079

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open DyadicBox
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel03 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨3,by decide⟩,k,t) j = true) :
    KeptChunk (⟨3,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P060.row j h
  · exact P061.row j h
  · exact P062.row j h
  · exact P063.row j h
  · exact P064.row j h
  · exact P065.row j h
  · exact P066.row j h
  · exact P067.row j h
  · exact P068.row j h
  · exact P069.row j h
  · exact P070.row j h
  · exact P071.row j h
  · exact P072.row j h
  · exact P073.row j h
  · exact P074.row j h
  · exact P075.row j h
  · exact P076.row j h
  · exact P077.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P079.row j h
#print axioms keptPanel03
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
