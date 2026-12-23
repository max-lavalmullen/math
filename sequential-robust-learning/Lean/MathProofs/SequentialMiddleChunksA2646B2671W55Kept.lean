import MathProofs.SequentialMiddleChunksA2646B2671W55
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel00
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel01
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel02
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel03
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel04
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel05
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel06
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel07
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel08
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel09
import MathProofs.SequentialMiddleChunksA2646B2671W55KeptPanel10

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open DyadicBox
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem all_kept_chunks (p : MiddleCurvTimeW48) (j : Fin 5) (h : ¬ useCheap p j = true) :
    KeptChunk p j := by
  rcases p with ⟨i,k,t⟩
  fin_cases i
  · exact keptPanel00 k t j h
  · exact keptPanel01 k t j h
  · exact keptPanel02 k t j h
  · exact keptPanel03 k t j h
  · exact keptPanel04 k t j h
  · exact keptPanel05 k t j h
  · exact keptPanel06 k t j h
  · exact keptPanel07 k t j h
  · exact keptPanel08 k t j h
  · exact keptPanel09 k t j h
  · exact keptPanel10 k t j h
#print axioms all_kept_chunks
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
