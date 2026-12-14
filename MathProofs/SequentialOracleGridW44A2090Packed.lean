import MathProofs.SequentialOracleCacheW44
import MathProofs.SequentialObsCacheN16W40Certified

namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2090
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
def A : DyadicBox := ratio 2090 1000
def E : DyadicBox := ⟨38310567190444222219567450215119166613,38310567190445773766575788453111067587⟩
def literal : DyadicBox := ⟨5463656416245544185368526539418381661,5463656416246732947354924927263254939⟩
def xs : Array DyadicBox := #[⟨4339661790870774957854358236256874111,4339661790871748678383472603931641022⟩,⟨1016099500295338312840484648015067691,1016099500295533223897452471863143164⟩,⟨100567777173214371671566823644978463,100567777173233064245455257785687156⟩,⟨6915019539975572485119288956182292,6915019539976921904539270519094012⟩,⟨392344202250093231471947942775631,392344202250177106236775810480214⟩,⟨19142963092776367050454653610689,19142963092780697215672822154735⟩,⟨810396880278978676195588645230,810396880279172829878765775976⟩,⟨29822458303426818003386555404,29822458303434469982188729077⟩,⟨954344441188797658818220730,954344441189061602204543086⟩,⟨26558560552413910750973961,26558560552421833985370583⟩,⟨642738840188405775372091,642738840188607202475579⟩,⟨13526403897186555798653,13526403897191021758894⟩,⟨247533615313146434875,247533615313233999278⟩,⟨3938912918605995118,3938912918607483274⟩,⟨54499886989631300,54499886989653170⟩,⟨655660331265422,655660331265719⟩]
def chunk (j : Fin 16) : DyadicBox := xs[j.val]?.getD (integer 0)
theorem E_checked : oracleCachedE_W44 A = some E := by decide +kernel

end MathProofs.SequentialRobustLearning.OracleGridW44.A2090


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2090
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2090


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2090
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2090


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2090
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2090


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2090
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2090


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2090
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
theorem checked : oracleShortBoxW39 (ratio 2090 1000) = some literal := by
  change oracleShortBoxW39 A = some literal
  rw [oracleCachedBox_eq_w44 A E ObsCacheN16W40.table E_checked ObsCacheN16W40.all_cached]
  have h : oracleCachedChunkW44 A E ObsCacheN16W40.table = (fun j ↦ some (chunk j)) :=
    funext all_chunks
  rw [h]
  decide +kernel
#print axioms checked

end MathProofs.SequentialRobustLearning.OracleGridW44.A2090
