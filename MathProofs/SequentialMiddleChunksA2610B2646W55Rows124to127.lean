import MathProofs.SequentialMiddleChunksA2610B2646W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P124
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨195295689889606856595774936587575093637,195295689889606856595774936587575093638⟩,⟨509721750611873895714972584493570994392,516752395447899742552420482210723697767⟩,⟨431798770345920759933258384795128532031,431994066035810366789854159731716107128⟩,⟨142228892587714699458060220939997939698,142293220445058758571338402858107391510⟩⟩
def K : DyadicBox := ⟨1657393745821409827306336381096193535385,1659399262968583325562991349449099222911⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P124

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P125
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨206856198289684054770031417649969156264,206856198289684054770031417649969156265⟩,⟨539894677536075382949782000066419497848,547341500674504008921503131101818387478⟩,⟨457359054418491445096539464424081804499,457565910616781129151309495841731773659⟩,⟨169011193575275102745011393934293181760,169087634639759623370404886197492771628⟩⟩
def K : DyadicBox := ⟨1828295265754666882671899735878388105063,1830670123149911850114515555200440034201⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P125

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P126
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨193174169880298586029422523333408023701,193174169880298586029422523333408023702⟩,⟨504184583387579309536792785900194941859,511138853503270058633851996740197630716⟩,⟨427108089605340173711053199090165140402,427301263775220472297082621613498548430⟩,⟨137643914933252720267791308175109450016,137706169078405706572751865076138445705⟩⟩
def K : DyadicBox := ⟨1628809513452043060034059374651278828941,1630754773716087679576161387877013498685⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P126

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P127
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨208977718298992325336383830904136226201,208977718298992325336383830904136226202⟩,⟨545431844760369969127961798659795550384,552955042619133692840071616572344454531⟩,⟨462049735159072031318744650129045196130,462258712877371023644081033959949332360⟩,⟨174264852008418636930478065665840214648,174343669218734520529270683515530780105⟩⟩
def K : DyadicBox := ⟨1862661508487493076000488572895451277531,1865112430871442332833086436050487781743⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P127
