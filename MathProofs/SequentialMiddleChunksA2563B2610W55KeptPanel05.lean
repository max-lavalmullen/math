import MathProofs.SequentialMiddleChunksA2563B2610W55Data
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows100to103
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows104to107
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows108to111
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows112to115
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows116to119

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open DyadicBox
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel05 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨5,by decide⟩,k,t) j = true) :
    KeptChunk (⟨5,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P100.row j h
  · exact P101.row j h
  · exact P102.row j h
  · exact P103.row j h
  · exact P104.row j h
  · exact P105.row j h
  · exact P106.row j h
  · exact P107.row j h
  · exact P108.row j h
  · exact P109.row j h
  · exact P110.row j h
  · exact P111.row j h
  · exact P112.row j h
  · exact P113.row j h
  · exact P114.row j h
  · exact P115.row j h
  · exact P116.row j h
  · exact P117.row j h
  · exact P118.row j h
  · exact P119.row j h
#print axioms keptPanel05
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
