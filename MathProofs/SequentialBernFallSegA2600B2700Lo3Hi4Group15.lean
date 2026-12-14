import MathProofs.SequentialBernFallSegA2600B2700Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 30 0 12 = some ⟨44685749282238851210562173955655778,256705432915505870480110505494761014⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk030_00
  exact h00
theorem chunk031_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 31 0 12 = some ⟨36710811432527107553354181830177316,225433517531358755670376732589688555⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk031_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo3Hi4
