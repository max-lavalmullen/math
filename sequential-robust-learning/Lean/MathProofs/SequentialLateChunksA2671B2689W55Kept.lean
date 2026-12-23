import MathProofs.SequentialLateChunksA2671B2689W55
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel00
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel01
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel02
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel03
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel04
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel05
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel06
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel07
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel08
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel09
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel10
import MathProofs.SequentialLateChunksA2671B2689W55KeptPanel11

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open DyadicBox
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem all_kept_chunks (p : LateCurvTimeW48) (j : Fin 6) (h : ¬ useCheap p j = true) :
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
  · exact keptPanel11 k t j h
#print axioms all_kept_chunks
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
