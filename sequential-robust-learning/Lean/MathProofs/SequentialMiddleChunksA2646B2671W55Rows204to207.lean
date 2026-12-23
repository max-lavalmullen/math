import MathProofs.SequentialMiddleChunksA2646B2671W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P204
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨319034732406311752400638430199127170530,319034732406311752400638430199127170531⟩,⟨844165901947100896852089286306890493221,852141770257258690662105247061868672489⟩,⟨705385793350355284557811569170270174041,705704828082761596310212207600469301215⟩,⟨620045772374395341626560929365732868991,620326209177821119709612291161013616568⟩⟩
def K : DyadicBox := ⟨6351456372180149005359374380839020205939,6366876178518689024709117198891817551866⟩
def mask : ℕ := 1267650505780899744103262060543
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

theorem detail4 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P204

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P205
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨330595240806388950574894911261521233157,330595240806388950574894911261521233158⟩,⟨874755007173705163221171935197985182932,883019888193864886985544307979523213766⟩,⟨730946077422925969721092648799223446509,731276672663732358671667543710484967746⟩,⟨689921444856207147998713261403883215049,690233485310687567332950580834640285713⟩⟩
def K : DyadicBox := ⟨7442554846937543759082674248252990084848,7461693758783103745082906490809587046912⟩
def mask : ℕ := 1267650600228229401494555721727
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

theorem detail4 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P205

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P206
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨316913212397003481834286016944960100594,316913212397003481834286016944960100595⟩,⟨838552360002471212933520800836364426171,846475190312396299979377951259988428690⟩,⟨700695112609774698335606383465306782413,701012025822171701817440669482251742517⟩,⟨607758287518955713330371840409045155094,608033166889158768831651972403802751287⟩⟩
def K : DyadicBox := ⟨6173119567397564570283745126590289173369,6187946963307471683507577156286039518272⟩
def mask : ℕ := 1267650222438334311172245815295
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

theorem detail4 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P206

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P207
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨332716760815697221141247324515688303094,332716760815697221141247324515688303095⟩,⟨880368549118334847139740420668511249986,888686468138727277668271603781403457567⟩,⟨735636758163506555943297834504186838140,735969474924322253164439081828702526447⟩,⟨703289106354132365133298730229788575664,703607192788485206546746626534731944546⟩⟩
def K : DyadicBox := ⟨7666954415168795725405322249702164463075,7686876975752786146932298587821809246226⟩
def mask : ℕ := 1267650599933081496315202895871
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

theorem detail4 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (literalChunk p 4) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P207
