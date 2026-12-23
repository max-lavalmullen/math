import MathProofs.SequentialMiddleChunksA2563B2610W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P176
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨248035344936203936768710315534731019838,248035344936203936768710315534731019839⟩,⟨635714589071490689938204538715515603844,647372250283492274966333923545647961781⟩,⟨548406147653946904195618507647290284861,548654182998883108132387217962825015885⟩,⟨291373847464614657075464357775083419879,291505631203856907033436073902525791402⟩⟩
def K : DyadicBox := ⟨2715020731574892020464444347223168010507,2719520162568992019592000877418485911472⟩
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

theorem detail3 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P176

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P177
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨277855585759791870401959532314365306957,277855585759791870401959532314365306958⟩,⟨712143866302346563840222281321718281730,725203078833056781749114379340493451162⟩,⟨614338700114899825458732525947061693681,614616555700659617329134485479376058992⟩,⟨409606885217554122025628948598925125426,409792143872107516020213131750711161221⟩⟩
def K : DyadicBox := ⟨3780422375292784244071592661611917713895,3787821758495355316877844375929377560064⟩
def mask : ℕ := 1267650600228229397098648305663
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

theorem detail3 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P177

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P178
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨247584367603107899080977254941240418006,247584367603107899080977254941240418007⟩,⟨634558734166765545344544704414399191348,646195199444111616601350635396637490999⟩,⟨547409036770471564868040710675082564211,547656621138074672767121687930023804632⟩,⟨289787409505435298444352269906489367626,289918475724117087362689833122186558664⟩⟩
def K : DyadicBox := ⟨2702241024353310461693146442435784981199,2706707721786568184878179998907501898506⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P178

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P179
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55
open MiddleScalarA2563B2610W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨278306563092887908089692592907855908788,278306563092887908089692592907855908789⟩,⟨713299721207071708433882115622834694223,726380129672437440114097667489503921940⟩,⟨615335810998375164786310322919269414330,615614117561468052694400015512177270242⟩,⟨411604578375016830653160708311628365136,411790740554290922390226814466450449436⟩⟩
def K : DyadicBox := ⟨3800490891323381739262648562861426126833,3807947795664172071110140857048593944874⟩
def mask : ℕ := 1267650600228229400397183188991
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

theorem detail3 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2563B2610W55.P179
