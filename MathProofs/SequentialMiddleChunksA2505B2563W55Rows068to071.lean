import MathProofs.SequentialMiddleChunksA2505B2563W55Data

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P069
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨118109746382407394338534742723859339610,118109746382407394338534742723859339611⟩,⟨295864914687930522818029530523267645722,302715279978110151689664545601251487424⟩,⟨261140649251502748882500316162452999877,261258758997885156276838850905176859220⟩,⟨31460604523395773315336134171981206405,31474833652533446663737462138589972220⟩⟩
def K : DyadicBox := ⟨994622597260063652074118471651180847443,995366156168331837424364472765354229187⟩
def mask : ℕ := 1267650600228229260759214850047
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P069

open Set
namespace MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P071
open DyadicBox MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55
open MiddleScalarA2505B2563W48
set_option maxRecDepth 65536
set_option maxHeartbeats 65000000
def p : MiddleCurvTimeW48 := (⟨3,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨119815461640247536356377072848960864222,119815461640247536356377072848960864223⟩,⟨300137731408820078572724567486646964876,307087028183954435681394437711886695004⟩,⟨264911985686587302883949708069052470794,265031801148227550420306085141901431662⟩,⟨32843425649888607385999685248751519733,32858280206944187941126776920053533089⟩⟩
def K : DyadicBox := ⟨1003179872192219310885456430708916556680,1003937609781058842355980510095243620377⟩
def mask : ℕ := 1267650600228229260759214850047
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
end MathProofs.SequentialRobustLearning.ChunkMixA2505B2563W55.P071
