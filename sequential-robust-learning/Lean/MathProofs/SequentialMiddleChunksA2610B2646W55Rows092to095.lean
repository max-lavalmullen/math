import MathProofs.SequentialMiddleChunksA2610B2646W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P092
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨126227481499693232903634134383641662008,126227481499693232903634134383641662009⟩,⟨329453726714199337878485090741304737840,333997916048188294263015919579115837676⟩,⟨279088961595821737949935071122231714699,279215189077321431182838705256615356365⟩,⟨38403570527727027462020565621483554129,38420939849539658410669150228277531318⟩⟩
def K : DyadicBox := ⟨1037150592459369036211687894320026235263,1037965263826976566661698165965692033666⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P092

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P093
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨152185364162892782657308726242350511000,152185364162892782657308726242350511001⟩,⟨397203800465150162735575775492534833709,402682473575014302911238889637259452109⟩,⟨336481840164155942455309593721836979820,336634025528318835237966902448079330335⟩,⟨67302084598730734797481086776057455772,67332524257074801163287274513179146169⟩⟩
def K : DyadicBox := ⟨1208080068940285442778212490670085820656,1209195894833465316471966992134313223835⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P093

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P094
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨125096545993468908027837875252384040725,125096545993468908027837875252384040726⟩,⟨326501985042953849952656854408722346292,331005460698718730641659017917808171762⟩,⟨276588463191559755649549542183021114042,276713559737553224557577380058273498087⟩,⟨37380560459566722964777932039944776834,37397467090258521573084027893422816088⟩⟩
def K : DyadicBox := ⟨1030946474171132379996297632731568033348,1031750671391657884358435422797794769832⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P094

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P095
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨4,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨153316299669117107533104985373608132283,153316299669117107533104985373608132284⟩,⟨400155542136395650661404011825117225258,405674928924483866532595791298567118024⟩,⟨338982338568417924755695122661047580477,339135654868087041863228227646421188613⟩,⟨68813688829254753976382299029601241400,68844812162058577926620373339429193120⟩⟩
def K : DyadicBox := ⟨1216923084833459338494239079328571295003,1218055116025829125167031043157013889237⟩
def mask : ℕ := 1267650595505862918627057991679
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P095
