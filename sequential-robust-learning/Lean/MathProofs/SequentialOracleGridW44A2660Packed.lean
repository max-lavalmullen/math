import MathProofs.SequentialOracleCacheW44
import MathProofs.SequentialObsCacheN16W40Certified

namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2660
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
def A : DyadicBox := ratio 2660 1000
def E : DyadicBox := ⟨9894467513248646425866007039978349539,9894467513249098771120760683964220809⟩
def literal : DyadicBox := ⟨1129228468380430737768009405943501650,1129228468380681964363786431566679342⟩
def xs : Array DyadicBox := #[⟨991464774663191238817703374137532361,991464774663415061377604884710941519⟩,⟨131209678787310122278282650089475039,131209678787336209777214430245209737⟩,⟨6325330617028814475188376922140592,6325330617030082005102986469522259⟩,⟨221915606831796187066763099369599,221915606831843608932811352287383⟩,⟨6595008094433049765604911675594,6595008094434591355744676280294⟩,⟨169821910155200046154054887696,169821910155242569417962665310⟩,⟨3800826059968753719127518082,3800826059969781487209244030⟩,⟨73967764596482059118725910,73967764596503569509600162⟩,⟨1251697086712921607130476,1251697086713310348786830⟩,⟨18417822275033965414769,18417822275040087552711⟩,⟨235638889888460601404,235638889888544558477⟩,⟨2621275469048541323,2621275469049531440⟩,⟨25352633159403045,25352633159413278⟩,⟨213189748313968,213189748314079⟩,⟨1558586599075,1558586599096⟩,⟨9906172717,9906172737⟩]
def chunk (j : Fin 16) : DyadicBox := xs[j.val]?.getD (integer 0)
theorem E_checked : oracleCachedE_W44 A = some E := by decide +kernel

end MathProofs.SequentialRobustLearning.OracleGridW44.A2660


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2660
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
theorem checked00 : oracleCachedChunkW44 A E ObsCacheN16W40.table 0 =
    some (chunk 0) := by decide +kernel
theorem checked01 : oracleCachedChunkW44 A E ObsCacheN16W40.table 1 =
    some (chunk 1) := by decide +kernel
theorem checked02 : oracleCachedChunkW44 A E ObsCacheN16W40.table 2 =
    some (chunk 2) := by decide +kernel
theorem checked03 : oracleCachedChunkW44 A E ObsCacheN16W40.table 3 =
    some (chunk 3) := by decide +kernel

end MathProofs.SequentialRobustLearning.OracleGridW44.A2660


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2660
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
theorem checked04 : oracleCachedChunkW44 A E ObsCacheN16W40.table 4 =
    some (chunk 4) := by decide +kernel
theorem checked05 : oracleCachedChunkW44 A E ObsCacheN16W40.table 5 =
    some (chunk 5) := by decide +kernel
theorem checked06 : oracleCachedChunkW44 A E ObsCacheN16W40.table 6 =
    some (chunk 6) := by decide +kernel
theorem checked07 : oracleCachedChunkW44 A E ObsCacheN16W40.table 7 =
    some (chunk 7) := by decide +kernel

end MathProofs.SequentialRobustLearning.OracleGridW44.A2660


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2660
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
theorem checked08 : oracleCachedChunkW44 A E ObsCacheN16W40.table 8 =
    some (chunk 8) := by decide +kernel
theorem checked09 : oracleCachedChunkW44 A E ObsCacheN16W40.table 9 =
    some (chunk 9) := by decide +kernel
theorem checked10 : oracleCachedChunkW44 A E ObsCacheN16W40.table 10 =
    some (chunk 10) := by decide +kernel
theorem checked11 : oracleCachedChunkW44 A E ObsCacheN16W40.table 11 =
    some (chunk 11) := by decide +kernel

end MathProofs.SequentialRobustLearning.OracleGridW44.A2660


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2660
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
theorem checked12 : oracleCachedChunkW44 A E ObsCacheN16W40.table 12 =
    some (chunk 12) := by decide +kernel
theorem checked13 : oracleCachedChunkW44 A E ObsCacheN16W40.table 13 =
    some (chunk 13) := by decide +kernel
theorem checked14 : oracleCachedChunkW44 A E ObsCacheN16W40.table 14 =
    some (chunk 14) := by decide +kernel
theorem checked15 : oracleCachedChunkW44 A E ObsCacheN16W40.table 15 =
    some (chunk 15) := by decide +kernel

end MathProofs.SequentialRobustLearning.OracleGridW44.A2660


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2660
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
theorem all_chunks (j : Fin 16) : oracleCachedChunkW44 A E ObsCacheN16W40.table j =
    some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
theorem checked : oracleShortBoxW39 (ratio 2660 1000) = some literal := by
  change oracleShortBoxW39 A = some literal
  rw [oracleCachedBox_eq_w44 A E ObsCacheN16W40.table E_checked ObsCacheN16W40.all_cached]
  have h : oracleCachedChunkW44 A E ObsCacheN16W40.table = (fun j ↦ some (chunk j)) :=
    funext all_chunks
  rw [h]
  decide +kernel
#print axioms checked

end MathProofs.SequentialRobustLearning.OracleGridW44.A2660
