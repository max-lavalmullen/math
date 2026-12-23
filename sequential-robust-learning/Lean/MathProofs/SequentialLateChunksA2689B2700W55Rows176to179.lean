import MathProofs.SequentialLateChunksA2689B2700W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P176
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨227365732858186942037984455906836768185,227365732858186942037984455906836768186⟩,⟨611386455655664687140140201933484069649,613887478717104743502558030948459274103⟩,⟨502705635349451328845983632010016094456,502933001082309515788021616465922931228⟩,⟨224432054962616960976529548726062518436,224533561997878207905962624053392261783⟩⟩
def K : DyadicBox := ⟨2206427285892484299026307759594717621058,2209669124399705762662745901003662069745⟩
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
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P176

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P177
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨254700953613142547868462904621501531377,254700953613142547868462904621501531378⟩,⟨684890864265740311218296750527217617872,687692574755484879244849842478054134722⟩,⟨563143808438658173337171482118139885874,563398509392271315885039945022761387409⟩,⟨315501599666993365981546371866417443251,315644296003342073971587776828817451150⟩⟩
def K : DyadicBox := ⟨2914029753291026179230037873961527815648,2919045805719383195037693054871158752848⟩
def mask : ℕ := 1329227995784915872903807057595990015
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
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P177

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P178
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨226952336969515574157562483696137049839,226952336969515574157562483696137049840⟩,⟨610274834111027378909685518658912527016,612771309817692050225418705979570034569⟩,⟨501791617039598934462370651452159017193,502018569376568450036528213935855154247⟩,⟨223210093779938878604995874563389669160,223311048141666575972071856415295318046⟩⟩
def K : DyadicBox := ⟨2197697094307712653941654251524703519213,2200918211042613531977551905204767162444⟩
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
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P178

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P179
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55
open LateScalarA2689B2700W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : LateCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨255114349501813915748884876832201249723,255114349501813915748884876832201249724⟩,⟨686002485810377619448751433801789160505,688808743654897572521989167446943374256⟩,⟨564057826748510567720784462675996963137,564312941098012381636533347552829164390⟩,⟨317040332070108449999627837246977635417,317183724350556260243861047485443025581⟩⟩
def K : DyadicBox := ⟨2927022710713754489043870070504012621493,2932072930658434877986585149661367438950⟩
def mask : ℕ := 1329227995784915872903807049006055423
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
theorem row (j : Fin 6) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail0⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail2⟩
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail3⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2689B2700W55.P179
