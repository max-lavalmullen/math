import MathProofs.SequentialMiddleChunksA2610B2646W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P040
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨2,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨76153236766416392088421447096290495489,76153236766416392088421447096290495490⟩,⟨198759947960346783350779976921318193226,201501464483937773465963149016784651067⟩,⟨168374806490546642907499819529898285526,168450959727313059299588240976994576024⟩,⟨8432861229733444365349457945986465476,8436675278231740812371325633886052302⟩⟩
def K : DyadicBox := ⟨837408536473674718247531023611744399105,837904121016005290639164754004883734685⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P040

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P041
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨2,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨78520566379464727667657919918149600626,78520566379464727667657919918149600627⟩,⟨204938678250402939212587170986370457633,207765418640063669408622856103423843260⟩,⟨173608972264996512873191660939028766984,173687492831375977600859318858946916587⟩,⟨9244003969346925243550793199101736803,9248184884755946919373294688563112535⟩⟩
def K : DyadicBox := ⟨843906256142109817445301664980395608261,844411591304645630884178710379528199616⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P041

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P042
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨2,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨73813651183050580784831975477020061766,73813651183050580784831975477020061767⟩,⟨192653629587762015848411455995022361209,195310921030351836756665407112195083436⟩,⟨163201982765724834115263497779691356564,163275796416907884696048329755168376629⟩,⟨7679269640488276906904443176331853653,7682742851542319546844246180934446082⟩⟩
def K : DyadicBox := ⟨831229325432700654358813689236253935167,831715679691650559828225111715619744397⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P042

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P043
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55
open MiddleScalarA2610B2646W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨2,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨80860151962830538971247391537420034350,80860151962830538971247391537420034351⟩,⟨211044996622987706714955691912666289653,213955962093649606117920598008013410893⟩,⟨178781795989818321665427982689235695947,178862656141781152204399230080773115985⟩,⟨10095167103575253638351678488308948184,10099732986480534169169567081021887558⟩⟩
def K : DyadicBox := ⟨850575058741800510873026736321667104550,851090448392336657120102758329977427651⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2610B2646W55.P043
