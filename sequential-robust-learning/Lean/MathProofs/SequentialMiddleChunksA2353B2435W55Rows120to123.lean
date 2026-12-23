import MathProofs.SequentialMiddleChunksA2353B2435W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P120
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨199892279283121287893284940707842572382,199892279283121287893284940707842572383⟩,⟨470346533153184390412899465485553572814,486737700054400336020148830623596663753⟩,⟨441961829494981167532053003905039927536,442161721774264288819946288845747770112⟩,⟨152509856644693002138329178282327606300,152578834417938001234728241682726668995⟩⟩
def K : DyadicBox := ⟨1722180589764901948517635972064217475051,1724324323478045813513630675081500207961⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P120

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P121
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨202259608896169623472521413529701677519,202259608896169623472521413529701677520⟩,⟨475916859732687124030842886035388047201,492502147662173033155589641944823584762⟩,⟨447195995269431037497744845314170408994,447398254878327207121217366727700110675⟩,⟨157992816769765871085081909173344464382,158064274398336547643691172813857057997⟩⟩
def K : DyadicBox := ⟨1757140258613196024088210988376926204860,1759359498883783118048194440170763941669⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P121

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P122
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨197552693699755476589695469088572138659,197552693699755476589695469088572138660⟩,⟨464841488275524636415553438765410242264,481040809158904585495908467230673157638⟩,⟨436789005770159358739816682154832998574,436986558463859114216406377623921570717⟩,⟨147217256487461178721848837209122112736,147283840502154738730316430532147495879⟩⟩
def K : DyadicBox := ⟨1688706563177064973768509161965451999084,1690778601951473011121248194500029324599⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P122

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P123
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨204599194479535434776110885148972111243,204599194479535434776110885148972111244⟩,⟨481421904610346878028188912755531377754,498199038557668783679830005337747090880⟩,⟨452368818994252846289981167064377337958,452573418188732381724757277949526310072⟩,⟨163539102943953912936087513597386716800,163613069069211241707202885607154870002⟩⟩
def K : DyadicBox := ⟨1792804106033053763998980359810400034346,1795101023578813546625574319127546755825⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P123
