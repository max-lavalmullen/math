import MathProofs.SequentialOracleCacheW44
import MathProofs.SequentialObsCacheN16W40Certified

namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2500
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
def A : DyadicBox := ratio 2500 1000
def E : DyadicBox := ⟨14950963768620899268342426671992490783,14950963768621582912313979973494152120⟩
def literal : DyadicBox := ⟨1808303328374172150647801732834782205,1808303328374574578903556569966876891⟩
def xs : Array DyadicBox := #[⟨1551739168257058739907406073902020000,1551739168257410447412534713525567635⟩,⟨241705211939503914676788351205713624,241705211939551725024781393352987206⟩,⟨14235101754406708498031008153897448,14235101754409489778912208410421266⟩,⟨601748028862351850959868880797169,601748028862476001597098013382892⟩,⟨21420529728440934298890804176346,21420529728445742565591768567442⟩,⟨659785716531501999500140977192,659785716531660166539939106686⟩,⟨17659443795490608873961188634,17659443795495173108658287652⟩,⟨410985730489304526861363578,410985730489418744194498832⟩,⟨8317302518635124281378387,8317302518637609835206401⟩,⟨146364992530033228168802,146364992530080073336013⟩,⟨2239640630881367762870,2239640630882137172393⟩,⟨29798389718467622110,29798389718478490550⟩,⟨344721033830757484,344721033830891852⟩,⟨3467295755368047,3467295755369505⟩,⟨30321460178642,30321460178674⟩,⟨230533411872,230533411892⟩]
def chunk (j : Fin 16) : DyadicBox := xs[j.val]?.getD (integer 0)
theorem E_checked : oracleCachedE_W44 A = some E := by decide +kernel

end MathProofs.SequentialRobustLearning.OracleGridW44.A2500


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2500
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2500


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2500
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2500


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2500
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2500


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2500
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2500


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2500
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
theorem checked : oracleShortBoxW39 (ratio 2500 1000) = some literal := by
  change oracleShortBoxW39 A = some literal
  rw [oracleCachedBox_eq_w44 A E ObsCacheN16W40.table E_checked ObsCacheN16W40.all_cached]
  have h : oracleCachedChunkW44 A E ObsCacheN16W40.table = (fun j ↦ some (chunk j)) :=
    funext all_chunks
  rw [h]
  decide +kernel
#print axioms checked

end MathProofs.SequentialRobustLearning.OracleGridW44.A2500
