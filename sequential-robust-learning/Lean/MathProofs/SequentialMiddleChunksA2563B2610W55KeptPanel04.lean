import MathProofs.SequentialMiddleChunksA2563B2610W55Data
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows080to083
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows084to087
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows088to091
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows092to095
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows096to099

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open DyadicBox
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel04 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨4,by decide⟩,k,t) j = true) :
    KeptChunk (⟨4,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P080.row j h
  · exact P081.row j h
  · exact P082.row j h
  · exact P083.row j h
  · exact P084.row j h
  · exact P085.row j h
  · exact P086.row j h
  · exact P087.row j h
  · exact P088.row j h
  · exact P089.row j h
  · exact P090.row j h
  · exact P091.row j h
  · exact P092.row j h
  · exact P093.row j h
  · exact P094.row j h
  · exact P095.row j h
  · exact P096.row j h
  · exact P097.row j h
  · fin_cases j <;> exact False.elim (h (by decide +kernel))
  · exact P099.row j h
#print axioms keptPanel04
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
