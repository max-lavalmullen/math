import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 0 12 = some ⟨58857266291589953123486246878137717,3255827609006591552975767900516338112⟩ := by decide +kernel
theorem chunk028_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 12 12 = some ⟨176681571404391740450472144157893028,5630263357833104159223842617333943223⟩ := by decide +kernel
theorem chunk028_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 24 12 = some ⟨21226118898214962944039823037361060,276448610700100112544472360185612842⟩ := by decide +kernel
theorem chunk028_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 36 12 = some ⟨191325456301506582485978055775063,1174847548558229432589690824610627⟩ := by decide +kernel
theorem chunk028_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 48 12 = some ⟨55101097653453157972086465340,1772777840143571691950632108843⟩ := by decide +kernel
theorem chunk028_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 60 12 = some ⟨1732268997635716445775621,316773888789674028558991630⟩ := by decide +kernel
theorem chunk028_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 72 12 = some ⟨6033400145867507319,6270433651907070959981⟩ := by decide +kernel
theorem chunk028_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 84 12 = some ⟨2230138323823,13464938599597160⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk028_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 72 12 12 chunk028_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 60 12 24 chunk028_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 48 12 36 chunk028_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 36 12 48 chunk028_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 24 12 60 chunk028_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 12 12 72 chunk028_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 28 0 12 84 chunk028_00 h01
  exact h00
theorem chunk029_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 0 12 = some ⟨32166004879778145665149079418918304,2265430894206910290018974615526015803⟩ := by decide +kernel
theorem chunk029_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 12 12 = some ⟨106161271341072822467626076294498818,4327394082264392596690118296351933326⟩ := by decide +kernel
theorem chunk029_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 24 12 = some ⟨13408457219301354004436263866153796,219174268525404805725890993181641902⟩ := by decide +kernel
theorem chunk029_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 36 12 = some ⟨140714399903198007311861765752081,839019009408871879071846542955325⟩ := by decide +kernel
theorem chunk029_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 48 12 = some ⟨43367267603014286691321915895,1244421456839175637988410561983⟩ := by decide +kernel
theorem chunk029_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 60 12 = some ⟨1389837727275191744509324,237545072170649661181132093⟩ := by decide +kernel
theorem chunk029_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 72 12 = some ⟨4807479883182439185,4859080776877363902279⟩ := by decide +kernel
theorem chunk029_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 84 12 = some ⟨1812302482747,11155227431572456⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk029_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 72 12 12 chunk029_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 60 12 24 chunk029_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 48 12 36 chunk029_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 36 12 48 chunk029_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 24 12 60 chunk029_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 12 12 72 chunk029_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 29 0 12 84 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
