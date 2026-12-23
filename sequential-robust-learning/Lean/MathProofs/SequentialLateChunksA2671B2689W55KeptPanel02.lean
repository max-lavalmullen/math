import MathProofs.SequentialLateChunksA2671B2689W55Data
import MathProofs.SequentialLateChunksA2671B2689W55Rows040to043
import MathProofs.SequentialLateChunksA2671B2689W55Rows044to047
import MathProofs.SequentialLateChunksA2671B2689W55Rows048to051
import MathProofs.SequentialLateChunksA2671B2689W55Rows052to055
import MathProofs.SequentialLateChunksA2671B2689W55Rows056to059

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open DyadicBox
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel02 (k : Fin 10) (t : Bool) (j : Fin 6)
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
  · exact P048.row j h
  · exact P049.row j h
  · exact P050.row j h
  · exact P051.row j h
  · exact P052.row j h
  · exact P053.row j h
  · exact P054.row j h
  · exact P055.row j h
  · exact P056.row j h
  · exact P057.row j h
  · exact P058.row j h
  · exact P059.row j h
#print axioms keptPanel02
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
