import MathProofs.SequentialMiddleChunksA2353B2435W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P192
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨280901284645574352659713501398081758125,280901284645574352659713501398081758126⟩,⟨660960722771036451808305868789686376867,683994628111973548726402375904329081038⟩,⟨621072740351364893730626551591158767214,621353641636010468083286265092556848975⟩,⟨423224722295235090252569030235984029162,423416140080081420008449884614200213720⟩⟩
def K : DyadicBox := ⟨3918697099983670049557678531838282589753,3926494746085583750948030148178688924366⟩
def mask : ℕ := 1267650600228229313535767740415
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P192

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P193
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨306859167308773902413388093256790607116,306859167308773902413388093256790607117⟩,⟨722039620677544992378702183433228298543,747202072396864452376600007080285128331⟩,⟨678465618919699098236001074190764032333,678772478087007872138414462284020822944⟩,⟨551730711567479978960993598877476159525,551980250559595528476579756090898808182⟩⟩
def K : DyadicBox := ⟨5407680681938420458367827605722598734408,5420020312834471213215951836294690519318⟩
def mask : ℕ := 1267650600228229390501585879039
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P193

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P194
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨279770349139350027783917242266824136842,279770349139350027783917242266824136843⟩,⟨658299631524890615375557271053837193988,681240800154317317653838484919716773214⟩,⟨618572241947102911430241022651948166557,618852012296242261458024939894214990697⟩,⟨418133445454048983032346406205827248929,418322560535665468325441090243007632139⟩⟩
def K : DyadicBox := ⟨3866595211263481622520912094197017952607,3874242263593150802175121975930409518825⟩
def mask : ℕ := 1267650600228229313535767740415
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P194

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P195
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨307990102814998227289184352388048228400,307990102814998227289184352388048228401⟩,⟨724700711923690828811450781169077481424,749955900354520683449163898064897436158⟩,⟨680966117323961080536386603129974632992,681274107426776078763675787482362681224⟩,⟨557853464973656150509162111215199068465,558105773189383720002834278610592645623⟩⟩
def K : DyadicBox := ⟨5487641528930304333088604455725122681833,5500236665611180596994360585875543122696⟩
def mask : ℕ := 1267650600228229392700609134591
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P195
