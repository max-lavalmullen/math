import MathProofs.SequentialLateChunksA2671B2689W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P192
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨257492844258443156604737376281574944948,257492844258443156604737376281574944949⟩,⟨687763387014301671291253532048086677955,692398258210953648110138804821155026969⟩,⟨569316678655417819253074338958562203279,569574171499676262409679076334843778228⟩,⟨325990801721619158059125798173665939130,326138242156590491916230784966146113692⟩⟩
def K : DyadicBox := ⟨3003332852438910798113450230403097920660,3008584793305243421236298460397282917391⟩
def mask : ℕ := 1329227995784915872543518368401981439
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel

theorem detail3 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel

theorem detail4 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel

theorem detail5 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 5 =
      some (literalChunk p 5) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail5⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P192

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P193
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨281287570033042743878939085485391389857,281287570033042743878939085485391389858⟩,⟨751319099558257168900646297331480402307,756382275818851938290467200870217447329⟩,⟨621926817343057506716334318008200362973,622208104913090549460213257093685754367⟩,⟨424973134893701303239052361172407852043,425165343457651416899495170924181894501⟩⟩
def K : DyadicBox := ⟨3936702244967871489564134477041699688464,3944552079184381460304699038118915922575⟩
def mask : ℕ := 1329227995784915872903805960768716799
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel

theorem detail3 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel

theorem detail4 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel

theorem detail5 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 5 =
      some (literalChunk p 5) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail5⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P193

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P194
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨256456153377737525468590805411255458771,256456153377737525468590805411255458772⟩,⟨684994385671936930526606041253463330376,689610596432736205985040675750865928639⟩,⟨567024555118177668811054270764285819342,567281011271555406336522861569697074804⟩,⟨322069222163969442370401080243030132129,322214888931117325428913247172131457391⟩⟩
def K : DyadicBox := ⟨2969743518265858710798716047109663009992,2974906448501434923275672328788430549174⟩
def mask : ℕ := 1329227995784915872615575951165620223
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel

theorem detail3 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel

theorem detail4 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P194

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P195
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨282324260913748375015085656355710876033,282324260913748375015085656355710876034⟩,⟨754088100900621909665293788126103749883,759169937597069380415565329940506545657⟩,⟨624218940880297657158354386202476746908,624501265141211405533369471858832457788⟩,⟨429689214050889083522971510432540486182,429883555622146835256812745851098849146⟩⟩
def K : DyadicBox := ⟨3985557530590861092788989768637039193844,3993549347882520986340933076547962264030⟩
def mask : ℕ := 1329227995784915872903807060280344575
theorem aff : fixedAffineDataW43 aBox bBox (lateCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : lateCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail0 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 0 =
      some (literalChunk p 0) := by decide +kernel

theorem detail1 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel

theorem detail2 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 2 =
      some (literalChunk p 2) := by decide +kernel

theorem detail3 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 3 =
      some (literalChunk p 3) := by decide +kernel

theorem detail4 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel

theorem detail5 :
    lateCurvHybridChunkW48 bBox wBox K T LateObsCacheN6W40.table (lateCurvChooseW48 mask) 5 =
      some (literalChunk p 5) := by decide +kernel
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail5⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P195
