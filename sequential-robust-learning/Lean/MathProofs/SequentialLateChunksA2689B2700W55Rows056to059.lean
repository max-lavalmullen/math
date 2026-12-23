import MathProofs.SequentialLateChunksA2689B2700W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P057
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨2,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨84559770152673316136775600905617425649,84559770152673316136775600905617425650⟩,⟨227381221940538547091789590835205257570,228311379412217953569294122445167049256⟩,⟨186961651807560701978410853602320128109,187046211577713375294547629203225745538⟩,⟨11545193974935968256600562652765170127,11550415681844577921121865485263028642⟩⟩
def K : DyadicBox := ⟨861634525967055795211584056951206064531,862166694126806347995889535083335661387⟩
def mask : ℕ := 1329227995784915872903771875908255743
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P057
