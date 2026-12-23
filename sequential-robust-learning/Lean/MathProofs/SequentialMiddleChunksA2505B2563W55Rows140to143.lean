import MathProofs.SequentialMiddleChunksA2505B2563W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P140
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨230827039912297511844500814110730591606,230827039912297511844500814110730591607⟩,⟨578221734980305267170474539347380131972,591609703295218522857455586565802506289⟩,⟨510358585246089798688191299998825338040,510589412286002096200035800812936068635⟩,⟨234838825384036925016604857268634525849,234945039235409171477489798407154939483⟩⟩
def K : DyadicBox := ⟨2281543981438805804601309724967907584686,2284965396788672107773999573800154896958⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P140

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P141
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨233194369525345847423737286932589696743,233194369525345847423737286932589696744⟩,⟨584151895660991347796461903766137190341,597677169093461406947038666408227392756⟩,⟨515592751020539668653883141407955819498,515825945390065014501306878694888409198⟩,⟨242138603381232889323349797574390889895,242248118805647739114993103679128289672⟩⟩
def K : DyadicBox := ⟨2335066822475944898175051518125650830700,2338617564564572876283546551724504763623⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P141

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P142
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨228487454328931700540911342491460157882,228487454328931700540911342491460157883⟩,⟨572361073093973909854982912941107695494,585613345445051948486355770805612384655⟩,⟨505185761521267989895954978248618409076,505414248975596921596495889591109869238⟩,⟨227770213945367717512404570352986733879,227873230776641063381926236825330916037⟩⟩
def K : DyadicBox := ⟨2230372251776710774989350495279868103235,2233671085909499185250121882000209625874⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P142

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P143
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨235533955108711658727326758551860130466,235533955108711658727326758551860130467⟩,⟨590012557547322705111953530172409626817,603673526943627981318138482168417514388⟩,⟨520765574745361477446119463158162748460,521001108700470189104846789916714608594⟩,⟨249499929454851579636617696048696480539,249612774289521345163364244079473819525⟩⟩
def K : DyadicBox := ⟨2389751347620651684165230352568438261949,2393435372496184293533623286236218709029⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P143
