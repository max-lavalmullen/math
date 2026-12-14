import MathProofs.SequentialLateChunksA2671B2689W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P168
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨232015099403731685319717759934897150146,232015099403731685319717759934897150147⟩,⟨619712330507367331488966136786110288039,623888602296634501824721056464938436746⟩,⟨512985384781650756241895967216057598972,513217399881054487927215684975992496126⟩,⟨238483645024498500303698129622208782019,238591507369602298811298174004670206170⟩⟩
def K : DyadicBox := ⟨2308181361398034007553748506146275713170,2311666999700309975325984277606171908171⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P168

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P169
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨250051587067597804586729600593441149416,250051587067597804586729600593441149417⟩,⟨667887789057553736051154763185081310089,672388717624770496533715895995763250783⟩,⟨552864059006458745941259146912098381358,553114110593526343745845876512691822511⟩,⟨298537367316553522463923679333891033423,298672391001454722609768963675516492967⟩⟩
def K : DyadicBox := ⟨2773190994993107037557708879133740484814,2777840107217006240305816223310365180620⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P169

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P170
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨230451527084044888470028957320220752585,230451527084044888470028957320220752586⟩,⟨615536028841483897103447345002309630153,619684156328996705095907866234073603705⟩,⟨509528326382823248407234024635008083965,509758777909907293295704053592328304721⟩,⟨233694571114408570273881636291698136802,233800267437843400020726449333892482417⟩⟩
def K : DyadicBox := ⟨2273216920214636019645908967480766383370,2276618316663100248957453315724707989576⟩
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
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail4⟩
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P170

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P171
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55
open LateScalarA2671B2689W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨251615159387284601436418403208117546976,251615159387284601436418403208117546977⟩,⟨672064090723437170436673554968881967972,676593163592408293262529086226628083822⟩,⟨556321117405286253775921089493147896363,556572732564673538377357507896356013914⟩,⟨304172720299333347345678897284055389902,304310292764416718375685988598973551552⟩⟩
def K : DyadicBox := ⟨2819491113647583523028657072107720405263,2824260155618439784014487738677967998974⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2671B2689W55.P171
