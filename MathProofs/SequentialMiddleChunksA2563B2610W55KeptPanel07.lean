import MathProofs.SequentialMiddleChunksA2563B2610W55Data
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows140to143
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows144to147
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows148to151
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows152to155
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows156to159

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open DyadicBox
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel07 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨7,by decide⟩,k,t) j = true) :
    KeptChunk (⟨7,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P140.row j h
  · exact P141.row j h
  · exact P142.row j h
  · exact P143.row j h
  · exact P144.row j h
  · exact P145.row j h
  · exact P146.row j h
  · exact P147.row j h
  · exact P148.row j h
  · exact P149.row j h
  · exact P150.row j h
  · exact P151.row j h
  · exact P152.row j h
  · exact P153.row j h
  · exact P154.row j h
  · exact P155.row j h
  · exact P156.row j h
  · exact P157.row j h
  · exact P158.row j h
  · exact P159.row j h
#print axioms keptPanel07
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
