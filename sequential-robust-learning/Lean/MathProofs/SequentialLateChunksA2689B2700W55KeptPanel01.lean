import MathProofs.SequentialLateChunksA2689B2700W55Data
import MathProofs.SequentialLateChunksA2689B2700W55Rows024to027
import MathProofs.SequentialLateChunksA2689B2700W55Rows028to031
import MathProofs.SequentialLateChunksA2689B2700W55Rows032to035

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open DyadicBox
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel01 (k : Fin 10) (t : Bool) (j : Fin 6)
    (h : ¬ useCheap (⟨1,by decide⟩,k,t) j = true) :
    KeptChunk (⟨1,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P025.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P027.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P029.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P031.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P033.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
#print axioms keptPanel01
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
