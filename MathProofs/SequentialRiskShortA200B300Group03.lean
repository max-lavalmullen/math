import MathProofs.SequentialRiskShortA200B300Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA200B300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 0 8 = some ⟨1488790127920502282276659525711904426,21513138815772301269166879547451632418⟩ := by decide +kernel
theorem chunk006_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 8 8 = some ⟨3711903961970373106337999507209141984,32400611660657576405217578157016121150⟩ := by decide +kernel
theorem chunk006_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 16 8 = some ⟨704060235256805859031851500463817684,5524877758046901663495004027453682017⟩ := by decide +kernel
theorem chunk006_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 24 8 = some ⟨19930164452319317106756536324564385,175213240283078259171068127202185711⟩ := by decide +kernel
theorem chunk006_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 32 8 = some ⟨108551133066469636441913951370872,1225911365228606281032665292331898⟩ := by decide +kernel
theorem chunk006_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 40 8 = some ⟨130273359110284211880571460338,2192991162041289274760814407395⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk006_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 32 8 8 chunk006_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 24 8 16 chunk006_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 16 8 24 chunk006_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 8 8 32 chunk006_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 6 0 8 40 chunk006_00 h01
  exact h00
theorem chunk007_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 0 8 = some ⟨1617508540504069128252402424710125152,26257993473893154269027514783903328180⟩ := by decide +kernel
theorem chunk007_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 8 8 = some ⟨4437774617812359341195708993003113376,39837638501501006017356011913292225916⟩ := by decide +kernel
theorem chunk007_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 16 8 = some ⟨833340996972103572479034006628906585,6562403077730251469444838611704434007⟩ := by decide +kernel
theorem chunk007_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 24 8 = some ⟨21398445569100349139461662210613458,192976660787454159923713085262790627⟩ := by decide +kernel
theorem chunk007_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 32 8 = some ⟨104891174467034926510388443752300,1298891396341765470280262908932050⟩ := by decide +kernel
theorem chunk007_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 40 8 = some ⟨115553033061401063358251586281,2166869233752184452039757450190⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk007_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 32 8 8 chunk007_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 24 8 16 chunk007_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 16 8 24 chunk007_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 8 8 32 chunk007_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 7 0 8 40 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA200B300
