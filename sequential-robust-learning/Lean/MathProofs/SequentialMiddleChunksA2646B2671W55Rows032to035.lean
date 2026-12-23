import MathProofs.SequentialMiddleChunksA2646B2671W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P033
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨1,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨59381082275364110803661106033686453330,59381082275364110803661106033686453331⟩,⟨157122343700613437186487286565134355511,158606870757497539956578814215976516848⟩,⟨131291572910830048986894705440480748312,131350953993105413097698366546514434769⟩,⟨3998104846179057326455637039784433944,3999913125168735778435038051561812705⟩⟩
def K : DyadicBox := ⟨798174233522943749499435539677286833830,798611925916861117476897332942800879737⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P033

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P035
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨1,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨60512017781588435679457365164944074613,60512017781588435679457365164944074614⟩,⟨160114799050083000807844188226442021425,161627599494622711699830622355565623294⟩,⟨133792071315092031287280234379691348969,133852583332873619722959691744856293047⟩,⟨4230919448228005956753147619871681515,4232833025545160188303013358279583681⟩⟩
def K : DyadicBox := ⟨800462043767480652753679269841345057423,800903064772205427420650328882604031441⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P035
