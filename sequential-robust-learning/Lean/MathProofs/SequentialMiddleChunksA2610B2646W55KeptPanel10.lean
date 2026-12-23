import MathProofs.SequentialMiddleChunksA2610B2646W55Data
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows200to203
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows204to207
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows208to211
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows212to215
import MathProofs.SequentialMiddleChunksA2610B2646W55Rows216to219

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open DyadicBox
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel10 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨10,by decide⟩,k,t) j = true) :
    KeptChunk (⟨10,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P200.row j h
  · exact P201.row j h
  · exact P202.row j h
  · exact P203.row j h
  · exact P204.row j h
  · exact P205.row j h
  · exact P206.row j h
  · exact P207.row j h
  · exact P208.row j h
  · exact P209.row j h
  · exact P210.row j h
  · exact P211.row j h
  · exact P212.row j h
  · exact P213.row j h
  · exact P214.row j h
  · exact P215.row j h
  · exact P216.row j h
  · exact P217.row j h
  · exact P218.row j h
  · exact P219.row j h
#print axioms keptPanel10
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
