import MathProofs.SequentialMiddleChunksA2353B2435W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P080
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨138022758024768839990853193902066533936,138022758024768839990853193902066533937⟩,⟨324767549632281080498477565251562554351,336085415790312125377727527151532010137⟩,⟨305168317992763905219776411717469106532,305306340750788674059767264911371173069⟩,⟨50206732359418455792026781414903901357,50229440062882688472167906146434839355⟩⟩
def K : DyadicBox := ⟨1107684743809965343402360499352792495283,1108620812622001052694831053965656968962⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P080

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P081
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨140390087637817175570089666723925639073,140390087637817175570089666723925639074⟩,⟨330337876211783814116420985801397028738,341849863398084822513168338472758931146⟩,⟨310402483767213775185468253126599587990,310542873854851592361038342793323513632⟩,⟨52834692971155032030220326082758678644,52858589259246915807710249341954860775⟩⟩
def K : DyadicBox := ⟨1123203518108524114701983484172515370064,1124166852239541027449724244769766514003⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P081

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P083
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨142729673221182986873679138343196072796,142729673221182986873679138343196072797⟩,⟨335842921089443568113767012521540359288,347546754293580573037408701865682437261⟩,⟨315575307492035583977704574876806516951,315718037165256766964578254015149713028⟩,⟨55520410313810641074554679526139748167,55545521308977448239219787929362787405⟩⟩
def K : DyadicBox := ⟨1139018763078743784637771190398614521995,1140010083338194158192411452189727622426⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P083
