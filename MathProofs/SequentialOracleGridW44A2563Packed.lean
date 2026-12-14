import MathProofs.SequentialOracleCacheW44
import MathProofs.SequentialObsCacheN16W40Certified

namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2563
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
def A : DyadicBox := ratio 2563 1000
def E : DyadicBox := ⟨12746940268801173979034639452290639085,12746940268801756752344381323137079205⟩
def literal : DyadicBox := ⟨1506318157745834112433626219644081905,1506318157746169286580013517643299252⟩
def xs : Array DyadicBox := #[⟨1304861657890797454470817024163296488,1304861657891092664660233718779229380⟩,⟨190659387069803327569338897543052968,190659387069841161335816271173157133⟩,⟨10375717080989772344504149131559244,10375717080991813930741050683445433⟩,⟨407488611132838255794846933826636,407488611132923687735677783638174⟩,⟨13509437528192669745413271671404,13509437528195745456655195642548⟩,⟨387768834039906774614946879827,387768834040000782233358877671⟩,⟨9672917969684830567414386869,9672917969687367060879440381⟩,⟨209807504496669627403999283,209807504496728560583028414⟩,⟨3957176307002328465433629,3957176307003517602331245⟩,⟨64899622658236424158618,64899622658257335074762⟩,⟨925504826232189100892,925504826232508464052⟩,⟨11475775171248064468,11475775171252269556⟩,⟨123719910042211648,123719910042260024⟩,⟨1159682696990331,1159682696990834⟩,⟨9450809106216,9450809106240⟩,⟨66960343384,66960343405⟩]
def chunk (j : Fin 16) : DyadicBox := xs[j.val]?.getD (integer 0)
theorem E_checked : oracleCachedE_W44 A = some E := by decide +kernel

end MathProofs.SequentialRobustLearning.OracleGridW44.A2563


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2563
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2563


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2563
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2563


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2563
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2563


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2563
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A2563


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A2563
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
theorem checked : oracleShortBoxW39 (ratio 2563 1000) = some literal := by
  change oracleShortBoxW39 A = some literal
  rw [oracleCachedBox_eq_w44 A E ObsCacheN16W40.table E_checked ObsCacheN16W40.all_cached]
  have h : oracleCachedChunkW44 A E ObsCacheN16W40.table = (fun j ↦ some (chunk j)) :=
    funext all_chunks
  rw [h]
  decide +kernel
#print axioms checked

end MathProofs.SequentialRobustLearning.OracleGridW44.A2563
