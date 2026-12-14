import MathProofs.SequentialMiddleChunksA2353B2435W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P117
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55
open MiddleScalarA2353B2435W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨185051303872263198548311912105701249287,185051303872263198548311912105701249288⟩,⟨435425718011435306184177929184715039571,450599924928960888465139505977382542017⟩,⟨409148432861573931990317637665705462173,409333484165446195188865949577811163426⟩,⟨121000259313853859489582729555115894586,121054985799296579462214833910409931633⟩⟩
def K : DyadicBox := ⟨1526529102909589639409304152164986542089,1528262534834329518520704670193643459115⟩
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
end MathProofs.SequentialRobustLearning.ChunkMixA2353B2435W55.P117
