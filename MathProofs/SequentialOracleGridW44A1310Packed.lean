import MathProofs.SequentialOracleCacheW44
import MathProofs.SequentialObsCacheN16W40Certified

namespace MathProofs.SequentialRobustLearning.OracleGridW44.A1310
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
def A : DyadicBox := ratio 1310 1000
def E : DyadicBox := ⟨144275658370211598460619368929436636769,144275658370215962518278642253764366772⟩
def literal : DyadicBox := ⟨30719262376558027771385767876979070984,30719262376564442105783953067259827989⟩
def xs : Array DyadicBox := #[⟨18883502890747175486149688849153824730,18883502890751371251074920525953335950⟩,⟨8947757112211555837448658743680678855,8947757112213243354872379670892429863⟩,⟨2381982768242644267537700733262866895,2381982768243085567351728595533859224⟩,⟨435451166988953066638224138050063875,435451166989029446096461181394223588⟩,⟨62307010620014013984933420785354496,62307010620025794345590373130249799⟩,⟨7430825921402202793213451507130622,7430825921403623024958894195339902⟩,⟨758241058683972162324896568679540,758241058684128726206865397307278⟩,⟨66880269643598334791609548623036,66880269643612689499301065166284⟩,⟨5119230682613185750848108129130,5119230682614363872363898875464⟩,⟨340534537700891580737529844699,340534537700974035827537328513⟩,⟨19696873300496366472464533248,19696873300501482957161370077⟩,⟨990809284216895699383189019,990809284217165184626703164⟩,⟨43346974850137208424945399,43346974850149735093609806⟩,⟨1649305492375807764821251,1649305492376312564461254⟩,⟨54576616007941229888967,54576616007958762808572⟩,⟨1570587117319516497222,1570587117320052759251⟩]
def chunk (j : Fin 16) : DyadicBox := xs[j.val]?.getD (integer 0)
theorem E_checked : oracleCachedE_W44 A = some E := by decide +kernel

end MathProofs.SequentialRobustLearning.OracleGridW44.A1310


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A1310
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A1310


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A1310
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A1310


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A1310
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A1310


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A1310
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

end MathProofs.SequentialRobustLearning.OracleGridW44.A1310


namespace MathProofs.SequentialRobustLearning.OracleGridW44.A1310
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
theorem checked : oracleShortBoxW39 (ratio 1310 1000) = some literal := by
  change oracleShortBoxW39 A = some literal
  rw [oracleCachedBox_eq_w44 A E ObsCacheN16W40.table E_checked ObsCacheN16W40.all_cached]
  have h : oracleCachedChunkW44 A E ObsCacheN16W40.table = (fun j ↦ some (chunk j)) :=
    funext all_chunks
  rw [h]
  decide +kernel
#print axioms checked

end MathProofs.SequentialRobustLearning.OracleGridW44.A1310
