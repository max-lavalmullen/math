import MathProofs.SequentialMiddleChunksA2435B2505W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P089
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨149044507011583618289750616126747358834,149044507011583618289750616126747358835⟩,⟨362923374573206110535542750268629818760,373356490064016963815825293397502133882⟩,⟨329537405002611380038638612256238410381,329686449509622963656928362872365157744⟩,⟨63220478303246938626590073134421626878,63249071916228958951613406500832491482⟩⟩
def K : DyadicBox := ⟨1184192004604838079559262895689586640727,1185264348899690609993028125157326448879⟩
def mask : ℕ := 1267650600228193372699684241407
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
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P089

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P091
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨150750222269423760307592946251848883445,150750222269423760307592946251848883446⟩,⟨367076791226046856348988824123252031188,377629306784906519570520330360881453033⟩,⟨333308741437695934040088004162837881296,333459491659965357800395597109089730183⟩,⟨65415962538338686236947573343625759912,65445549133787957465458178306693885544⟩⟩
def K : DyadicBox := ⟨1197043904600517396206553613634863934489,1198139588488092487942112799345973778415⟩
def mask : ℕ := 1267650600228049257511608385535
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
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P091
