import MathProofs.SequentialMiddleChunksA2435B2505W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P080
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨138022758024768839990853193902066533936,138022758024768839990853193902066533937⟩,⟨336085415790312125377727527151532010134,345747008852045944177087250724676667513⟩,⟨305168317992763905219776411717469106532,305306340750788674059767264911371173069⟩,⟨50206732359418455792026781414903901357,50229440062882688472167906146434839355⟩⟩
def K : DyadicBox := ⟨1107684743809965343402360499352792495283,1108620812622001052694831053965656968962⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P080

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P081
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨140390087637817175570089666723925639073,140390087637817175570089666723925639074⟩,⟨341849863398084822513168338472758931142,351677169532732024803074615143433725881⟩,⟨310402483767213775185468253126599587990,310542873854851592361038342793323513632⟩,⟨52834692971155032030220326082758678644,52858589259246915807710249341954860775⟩⟩
def K : DyadicBox := ⟨1123203518108524114701983484172515370064,1124166852239541027449724244769766514003⟩
def mask : ℕ := 1267650600228227149696889520127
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
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P081

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P082
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨135683172441403028687263722282796100212,135683172441403028687263722282796100213⟩,⟨330388524894816374853487163758608504016,339886346965714586861595624318404231034⟩,⟨299995494267942096427540089967262177568,300131177440383499456227353689544973672⟩,⟨47696643797732536433132994906717511039,47718216228215454812342914850139816567⟩⟩
def K : DyadicBox := ⟨1092812518109194319418564504362051505198,1093722642425063454506795495280051625866⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P082

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P083
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55
open MiddleScalarA2435B2505W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨142729673221182986873679138343196072796,142729673221182986873679138343196072797⟩,⟨347546754293580573037408701865682437258,357537831419063382118566241549706162357⟩,⟨315575307492035583977704574876806516951,315718037165256766964578254015149713028⟩,⟨55520410313810641074554679526139748167,55545521308977448239219787929362787405⟩⟩
def K : DyadicBox := ⟨1139018763078743784637771190398614521995,1140010083338194158192411452189727622426⟩
def mask : ℕ := 1267650600228227149696889520127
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
end MathProofs.SequentialRobustLearning.ChunkMixA2435B2505W55.P083
