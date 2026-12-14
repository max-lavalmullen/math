import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 0 12 = some ⟨18372381932901253127300312552074025655,86910522678668051337493977702495733083⟩ := by decide +kernel
theorem chunk014_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 12 12 = some ⟨19280949770376075643440453693238639882,47236423243476908890422003519825003054⟩ := by decide +kernel
theorem chunk014_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 24 12 = some ⟨691411590448862073160635831318601355,3412401235756690322806461095939008511⟩ := by decide +kernel
theorem chunk014_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 36 12 = some ⟨1721277924452679216618853526495483,27923238954199343639717570502785653⟩ := by decide +kernel
theorem chunk014_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 48 12 = some ⟨437269471732042061944090384439,23658020030420764865726476911524⟩ := by decide +kernel
theorem chunk014_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 60 12 = some ⟨12156657466919930352656532,2139405093525258671060553565⟩ := by decide +kernel
theorem chunk014_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 72 12 = some ⟨36423651754145140173,21411071122907798726255⟩ := by decide +kernel
theorem chunk014_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 84 12 = some ⟨11604366501666,22717142862231770⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk014_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 72 12 12 chunk014_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 60 12 24 chunk014_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 48 12 36 chunk014_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 36 12 48 chunk014_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 24 12 60 chunk014_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 12 12 72 chunk014_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 14 0 12 84 chunk014_00 h01
  exact h00
theorem chunk015_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 0 12 = some ⟨14853258429647943490643457114717023048,77739674150805105359391935853494189244⟩ := by decide +kernel
theorem chunk015_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 12 12 = some ⟨16666185805116405280080239865727648256,44608331433416748518093388279963260595⟩ := by decide +kernel
theorem chunk015_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 24 12 = some ⟨665187465551968911208870607147901882,3079616830517992823408950378756139399⟩ := by decide +kernel
theorem chunk015_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 36 12 = some ⟨1633907912534741318612954346284056,26115592106822140093837378815700097⟩ := by decide +kernel
theorem chunk015_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 48 12 = some ⟨419526198727229958917108379242,23074686066152151633249159653394⟩ := by decide +kernel
theorem chunk015_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 60 12 = some ⟨11899874408051107365422978,2191875944552817369799728388⟩ := by decide +kernel
theorem chunk015_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 72 12 = some ⟨36133286058930081209,23023494880779424513231⟩ := by decide +kernel
theorem chunk015_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 84 12 = some ⟨11544368153353,25748441219158986⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk015_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 72 12 12 chunk015_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 60 12 24 chunk015_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 48 12 36 chunk015_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 36 12 48 chunk015_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 24 12 60 chunk015_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 12 12 72 chunk015_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 15 0 12 84 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
