import MathProofs.SequentialMiddleChunksA2505B2563W55Data
import MathProofs.SequentialMiddleChunksA2505B2563W55Rows180to183
import MathProofs.SequentialMiddleChunksA2505B2563W55Rows184to187
import MathProofs.SequentialMiddleChunksA2505B2563W55Rows188to191
import MathProofs.SequentialMiddleChunksA2505B2563W55Rows192to195
import MathProofs.SequentialMiddleChunksA2505B2563W55Rows196to199

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open DyadicBox
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel09 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨9,by decide⟩,k,t) j = true) :
    KeptChunk (⟨9,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P180.row j h
  · exact P181.row j h
  · exact P182.row j h
  · exact P183.row j h
  · exact P184.row j h
  · exact P185.row j h
  · exact P186.row j h
  · exact P187.row j h
  · exact P188.row j h
  · exact P189.row j h
  · exact P190.row j h
  · exact P191.row j h
  · exact P192.row j h
  · exact P193.row j h
  · exact P194.row j h
  · exact P195.row j h
  · exact P196.row j h
  · exact P197.row j h
  · exact P198.row j h
  · exact P199.row j h
#print axioms keptPanel09
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
