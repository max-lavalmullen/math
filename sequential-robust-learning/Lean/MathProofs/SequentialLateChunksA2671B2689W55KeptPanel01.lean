import MathProofs.SequentialLateChunksA2671B2689W55Data
import MathProofs.SequentialLateChunksA2671B2689W55Rows020to023
import MathProofs.SequentialLateChunksA2671B2689W55Rows024to027
import MathProofs.SequentialLateChunksA2671B2689W55Rows028to031
import MathProofs.SequentialLateChunksA2671B2689W55Rows032to035
import MathProofs.SequentialLateChunksA2671B2689W55Rows036to039

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open DyadicBox
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel01 (k : Fin 10) (t : Bool) (j : Fin 6)
    (h : ¬ useCheap (⟨1,by decide⟩,k,t) j = true) :
    KeptChunk (⟨1,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P020.row j h
  · exact P021.row j h
  · exact P022.row j h
  · exact P023.row j h
  · exact P024.row j h
  · exact P025.row j h
  · exact P026.row j h
  · exact P027.row j h
  · exact P028.row j h
  · exact P029.row j h
  · exact P030.row j h
  · exact P031.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P033.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P035.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P037.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P039.row j h
#print axioms keptPanel01
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
