import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 0 12 = some ⟨113025362014493045956393852693423805,408586232746091227542850918707182418⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 12 12 = some ⟨771423603822002848877074087133002393,2208360873817781724938195981135613438⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 24 12 = some ⟨1506195663727691305002340808492756789,4233406826747841184630808238521299586⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 36 12 = some ⟨1712513260621412624091485119613474892,5026038010162997245393021034697477855⟩ := by decide +kernel
theorem chunk006_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 48 12 = some ⟨1375525116213060551103934308423739882,4288521584930563967788266717319328017⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk006_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 36 12 12 chunk006_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 24 12 24 chunk006_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 12 12 36 chunk006_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 6 0 12 48 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 0 12 = some ⟨178607901942790138009013495086129068,599601409316492961258412344629949090⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 12 12 = some ⟨1220034675726218230312567670853708162,3164710708566078027725310965236463557⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 24 12 = some ⟨2340176386734259220238651002259340045,6058147622688839494681792594890064093⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 36 12 = some ⟨2616643921217771824119991571055839933,7100583158094726945188945965538101993⟩ := by decide +kernel
theorem chunk007_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 48 12 = some ⟨2055825011513814423590252821724827088,5957672288453382806622345035916895647⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk007_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 36 12 12 chunk007_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 24 12 24 chunk007_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 12 12 36 chunk007_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 7 0 12 48 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
