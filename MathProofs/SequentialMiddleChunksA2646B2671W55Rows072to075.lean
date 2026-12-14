import MathProofs.SequentialMiddleChunksA2646B2671W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P072
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨95292720870517008952418260980753642785,95292720870517008952418260980753642786⟩,⟨252144539423388005688098718555074138808,254526857445150930911909175079592979882⟩,⟨210692205844713106793796775028446304197,210787498565583623802749193289427057843⟩,⟨16523005023410525902639388289087762566,16530478114782489053205937085238412848⟩⟩
def K : DyadicBox := ⟨897469376975864784191446147262764686290,898056786177697821646807276014083441499⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P072

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P073
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨121250603533716558706092852839462491777,121250603533716558706092852839462491778⟩,⟨320829096950214014336321688613217753241,323860362038556928303974009934204315540⟩,⟨268085084413047311299171297628051569318,268206335016581027857877390480891031814⟩,⟨34037807642843812509761161159442438070,34053202399805750009765575976791801458⟩⟩
def K : DyadicBox := ⟨1010532881498178433812884835997759658638,1011302855266865224006394732303139506858⟩
def mask : ℕ := 1267650600228228838546749784063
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P073

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P074
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨94161785364292684076622001849496021502,94161785364292684076622001849496021503⟩,⟨249152084073918442066741816893766472894,251506128708025759168657366940003873435⟩,⟨208191707440451124493411246089235703540,208285869225815417177487868091085199565⟩,⟨15941673340626326731753583203009851878,15948883504959491058633616483517771308⟩⟩
def K : DyadicBox := ⟨893419430677906772295809049749546154261,894000530734207377042517317769939425510⟩
def mask : ℕ := 1267650600228229260759214850047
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P074

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P075
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨122381539039940883581889111970720113060,122381539039940883581889111970720113061⟩,⟨323821552299683577957678590274525419156,326881090775682100047225818073793421986⟩,⟨270585582817309293599556826567262169975,270707964356349234483138715679232890092⟩,⟨34999157007466456433048082990413133018,35014986567397467946586322738486589891⟩⟩
def K : DyadicBox := ⟨1016427491294781531681527026602259216543,1017207309347155576850693600495109573682⟩
def mask : ℕ := 1267650600228228838546749784063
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P075
