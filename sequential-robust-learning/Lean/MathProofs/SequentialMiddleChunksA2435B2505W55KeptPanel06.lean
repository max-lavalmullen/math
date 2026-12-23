import MathProofs.SequentialMiddleChunksA2435B2505W55Data
import MathProofs.SequentialMiddleChunksA2435B2505W55Rows120to123
import MathProofs.SequentialMiddleChunksA2435B2505W55Rows124to127
import MathProofs.SequentialMiddleChunksA2435B2505W55Rows128to131
import MathProofs.SequentialMiddleChunksA2435B2505W55Rows132to135
import MathProofs.SequentialMiddleChunksA2435B2505W55Rows136to139

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open DyadicBox
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel06 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨6,by decide⟩,k,t) j = true) :
    KeptChunk (⟨6,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P120.row j h
  · exact P121.row j h
  · exact P122.row j h
  · exact P123.row j h
  · exact P124.row j h
  · exact P125.row j h
  · exact P126.row j h
  · exact P127.row j h
  · exact P128.row j h
  · exact P129.row j h
  · exact P130.row j h
  · exact P131.row j h
  · exact P132.row j h
  · exact P133.row j h
  · exact P134.row j h
  · exact P135.row j h
  · exact P136.row j h
  · exact P137.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P139.row j h
#print axioms keptPanel06
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
