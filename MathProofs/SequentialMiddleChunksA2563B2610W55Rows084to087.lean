import MathProofs.SequentialMiddleChunksA2563B2610W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P084
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨133426168631254408693343189781799055191,133426168631254408693343189781799055192⟩,⟨341971270201905049481038595410750978454,348242300127574006689625725330495534052⟩,⟨295005258843703497620981792607557711027,295138685012334752029675135797339510085⟩,⟨45355806995859952798145577131060037079,45376320703230310081184087116193940312⟩⟩
def K : DyadicBox := ⟨1078890756081554143837839038298860484161,1079776760167118638459374747353594627392⟩
def mask : ℕ := 1267650600228227149696889520127
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P084

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P085
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨144986677031331606867599670844193117818,144986677031331606867599670844193117819⟩,⟨371600853231302908401657956373666960967,378415227051775493924435140903344037508⟩,⟨320565542916274182784262872236510983495,320710529593305514391130471907355176616⟩,⟨58196134852927255086943433964108039613,58222456035583486319456750759207138686⟩⟩
def K : DyadicBox := ⟨1154739623353901200926508226567947897013,1155758959991019073620675819875841902744⟩
def mask : ℕ := 1267650600228049257511608385535
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P085

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P086
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨131304648621946138126990776527631985254,131304648621946138126990776527631985255⟩,⟨336533814418047952019477360240320778205,342705132903279420511445926737119481516⟩,⟨290314578103122911398776606902594319396,290445882751744857536903597679121951385⟩,⟨43226508506672739450098019525057257862,43246059166332021557492907819731639259⟩⟩
def K : DyadicBox := ⟨1066175478183007882038440122052424819546,1067039594553415395816775043007885658201⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P086

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P087
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨147108197040639877433952084098360187754,147108197040639877433952084098360187755⟩,⟨377038309015160005863219191544097161213,383952394276070080102614939496720090041⟩,⟨325256223656854769006468057941474375124,325403331853895408883902010025572735315⟩,⟨60788366188894006508589440085489810276,60815859796396898415648955888332636971⟩⟩
def K : DyadicBox := ⟨1169943954742204694766737780562717665129,1170990571812222503677089350911646142220⟩
def mask : ℕ := 1267650297996053921899030249471
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P087
