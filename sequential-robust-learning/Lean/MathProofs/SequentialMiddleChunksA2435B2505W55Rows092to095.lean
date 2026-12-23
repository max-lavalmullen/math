import MathProofs.SequentialMiddleChunksA2435B2505W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P093
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨152185364162892782657308726242350511000,152185364162892782657308726242350511001⟩,⟨370571361736643925770546748400123494284,381224337228046420556558359237088030058⟩,⟨336481840164155942455309593721836979820,336634025528318835237966902448079330335⟩,⟨67302084598730734797481086776057455772,67332524257074801163287274513179146169⟩⟩
def K : DyadicBox := ⟨1208080068940285442778212490670085820656,1209195894833465316471966992134313223835⟩
def mask : ℕ := 1267650600227472796759304962047
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P093

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P095
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨153316299669117107533104985373608132283,153316299669117107533104985373608132284⟩,⟨373325189694300156843110639384735802108,384057330671138354370427988360888371372⟩,⟨338982338568417924755695122661047580477,339135654868087041863228227646421188613⟩,⟨68813688829254753976382299029601241400,68844812162058577926620373339429193120⟩⟩
def K : DyadicBox := ⟨1216923084833459338494239079328571295003,1218055116025829125167031043157013889237⟩
def mask : ℕ := 1267650297996053921899030249471
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact False.elim (h (by decide +kernel))
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P095
