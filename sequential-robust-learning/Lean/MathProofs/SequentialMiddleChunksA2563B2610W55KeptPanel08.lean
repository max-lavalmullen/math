import MathProofs.SequentialMiddleChunksA2563B2610W55Data
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows160to163
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows164to167
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows168to171
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows172to175
import MathProofs.SequentialMiddleChunksA2563B2610W55Rows176to179

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open DyadicBox
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000

theorem keptPanel08 (k : Fin 10) (t : Bool) (j : Fin 5)
    (h : ¬ useCheap (⟨8,by decide⟩,k,t) j = true) :
    KeptChunk (⟨8,by decide⟩,k,t) j := by
  fin_cases k <;> cases t
  · exact P160.row j h
  · exact P161.row j h
  · exact P162.row j h
  · exact P163.row j h
  · exact P164.row j h
  · exact P165.row j h
  · exact P166.row j h
  · exact P167.row j h
  · exact P168.row j h
  · exact P169.row j h
  · exact P170.row j h
  · exact P171.row j h
  · exact P172.row j h
  · exact P173.row j h
  · exact P174.row j h
  · exact P175.row j h
  · exact P176.row j h
  · exact P177.row j h
  · exact P178.row j h
  · exact P179.row j h
#print axioms keptPanel08
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
