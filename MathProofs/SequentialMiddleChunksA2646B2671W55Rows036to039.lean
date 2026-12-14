import MathProofs.SequentialMiddleChunksA2646B2671W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P037
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55
open MiddleScalarA2646B2671W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨1,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨61312261355558302743448418494149172394,61312261355558302743448418494149172395⟩,⟨162232243546807269059164515335518710154,163765050080696226627750725797872439468⟩,⟨135561409857139407365764453290563820163,135622722118494965668507901709057969338⟩,⟨4401004935431211492332200085904143234,4402995439698706386720410036191752531⟩⟩
def K : DyadicBox := ⟨802111012166624844069011336226702885922,802554435985129471654489313484267820745⟩
def mask : ℕ := 1267650600228229401496703205375
theorem aff : fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 bBox wBox p = some K := by decide +kernel

theorem detail1 :
    middleCurvHybridChunkW48 bBox wBox K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (literalChunk p 1) := by decide +kernel
theorem row (j : Fin 5) (h : ¬ useCheap p j = true) : KeptChunk p j := by
  fin_cases j
  · exact False.elim (h (by decide +kernel))
  · exact ⟨K,mask,coeff, by rw [aff]; exact detail1⟩
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
  · exact False.elim (h (by decide +kernel))
#print axioms row
end MathProofs.SequentialRobustLearning.ChunkMixA2646B2671W55.P037
