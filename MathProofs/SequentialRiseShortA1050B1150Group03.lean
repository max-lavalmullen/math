import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 0 12 = some ⟨-19790675049253184699163445583936819165,8249410906298902064504800840133895158⟩ := by decide +kernel
theorem chunk006_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 12 12 = some ⟨-36816367342182414347095184096519020834,10807789453975720330062778229153830637⟩ := by decide +kernel
theorem chunk006_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 24 12 = some ⟨-10149568599559206624968247031570912376,2913268318627368139195110201761362066⟩ := by decide +kernel
theorem chunk006_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 36 12 = some ⟨-681077989813643120970125395977533878,214808177778957547194880035719193227⟩ := by decide +kernel
theorem chunk006_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 48 12 = some ⟨-13009564945794183371510870986476871,4719309013837636324667898907876030⟩ := by decide +kernel
theorem chunk006_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 60 12 = some ⟨-78013804888041751899505886139468,32421431002781609670478991948568⟩ := by decide +kernel
theorem chunk006_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 72 12 = some ⟨-159874386507514052630578241549,74972388516010159443528523320⟩ := by decide +kernel
theorem chunk006_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 84 12 = some ⟨-111877568385077043192555947,56817332548070881985012297⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk006_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 72 12 12 chunk006_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 60 12 24 chunk006_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 48 12 36 chunk006_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 36 12 48 chunk006_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 24 12 60 chunk006_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 12 12 72 chunk006_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 6 0 12 84 chunk006_00 h01
  exact h00
theorem chunk007_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 0 12 = some ⟨-28901292557908586630045407575631224828,9613030108289989022434394828216831794⟩ := by decide +kernel
theorem chunk007_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 12 12 = some ⟨-50678554256896726778547948152150190716,8091662025368313863857666352768254144⟩ := by decide +kernel
theorem chunk007_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 24 12 = some ⟨-12508913680931720763998453988448954021,2251807995547015868111418505251402385⟩ := by decide +kernel
theorem chunk007_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 36 12 = some ⟨-699362388362137878165284104366336891,151774590531226190623577547825516322⟩ := by decide +kernel
theorem chunk007_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 48 12 = some ⟨-10942744438078335684853172731046655,2997442163304664747428032522474489⟩ := by decide +kernel
theorem chunk007_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 60 12 = some ⟨-55124140788559216013214918272035,18327164761124918790016403496234⟩ := by decide +kernel
theorem chunk007_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 72 12 = some ⟨-91887784778382675372502835619,35324236519678092924269321613⟩ := by decide +kernel
theorem chunk007_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 84 12 = some ⟨-55574895314587659630519570,24874370843383357225258432⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk007_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 72 12 12 chunk007_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 60 12 24 chunk007_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 48 12 36 chunk007_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 36 12 48 chunk007_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 24 12 60 chunk007_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 12 12 72 chunk007_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 7 0 12 84 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
