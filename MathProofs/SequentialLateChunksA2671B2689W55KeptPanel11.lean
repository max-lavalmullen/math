import MathProofs.SequentialLateChunksA2671B2689W55Data
import MathProofs.SequentialLateChunksA2671B2689W55Rows220to223
import MathProofs.SequentialLateChunksA2671B2689W55Rows224to227
import MathProofs.SequentialLateChunksA2671B2689W55Rows228to231
import MathProofs.SequentialLateChunksA2671B2689W55Rows232to235
import MathProofs.SequentialLateChunksA2671B2689W55Rows236to239

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open DyadicBox
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel11 (k : Fin 10) (t : Bool) (j : Fin 6)
    (h : ¬ useCheap (⟨11,by decide⟩,k,t) j = true) :
    KeptChunk (⟨11,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P220.row j h
  · exact P221.row j h
  · exact P222.row j h
  · exact P223.row j h
  · exact P224.row j h
  · exact P225.row j h
  · exact P226.row j h
  · exact P227.row j h
  · exact P228.row j h
  · exact P229.row j h
  · exact P230.row j h
  · exact P231.row j h
  · exact P232.row j h
  · exact P233.row j h
  · exact P234.row j h
  · exact P235.row j h
  · exact P236.row j h
  · exact P237.row j h
  · exact P238.row j h
  · exact P239.row j h
#print axioms keptPanel11
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
