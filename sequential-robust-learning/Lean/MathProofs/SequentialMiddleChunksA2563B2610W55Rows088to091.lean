import MathProofs.SequentialMiddleChunksA2563B2610W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P088
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨129368338651002397271192244499244814175,129368338651002397271192244499244814176⟩,⟨331571051962519144206065722651564458730,337651363879116256877811758143028965000⟩,⟨286033396757366300366606052587830284140,286162765096017302763877244832329528958⟩,⟨41342225882637981770345236537277685630,41360924311350165389418210411785726199⟩⟩
def K : DyadicBox := ⟨1054876045879615508177708601725392245044,1055720827016896567511680162670567002655⟩
def mask : ℕ := 1267650600228229401496703205375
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
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P088

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P089
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨149044507011583618289750616126747358834,149044507011583618289750616126747358835⟩,⟨382001071470688813676630829132853480691,389006163300233243736249108090810606560⟩,⟨329537405002611380038638612256238410381,329686449509622963656928362872365157744⟩,⟨63220478303246938626590073134421626878,63249071916228958951613406500832491482⟩⟩
def K : DyadicBox := ⟨1184192004604838079559262895689586640727,1185264348899690609993028125157326448879⟩
def mask : ℕ := 1267650222438334311172782686207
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
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P089

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P090
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨127662623393162255253349914374143289564,127662623393162255253349914374143289565⟩,⟨327199303756674860214335830540929251152,333199447056153486211243276516513985765⟩,⟨282262060322281746365156660681230813225,282389722945674908620410010595604956518⟩,⟨39728406567264855485720314455304494289,39746375091266332127731042774822949514⟩⟩
def K : DyadicBox := ⟨1045158559702509511077580429088292323254,1045986800275472967311271327279384331348⟩
def mask : ℕ := 1267650600228228838546749784063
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
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P090

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P091
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨150750222269423760307592946251848883445,150750222269423760307592946251848883446⟩,⟨386372819676533097668360721243488688269,393458080123196014402817589717325585795⟩,⟨333308741437695934040088004162837881296,333459491659965357800395597109089730183⟩,⟨65415962538338686236947573343625759912,65445549133787957465458178306693885544⟩⟩
def K : DyadicBox := ⟨1197043904600517396206553613634863934489,1198139588488092487942112799345973778415⟩
def mask : ℕ := 1267650524670365675582379786239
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
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P091
