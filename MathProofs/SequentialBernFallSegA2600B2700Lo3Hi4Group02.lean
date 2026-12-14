import MathProofs.SequentialBernFallSegA2600B2700Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 4 0 12 = some ⟨61046558605346415778779462430332287,573820205298711445910473126207031459⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk004_00
  exact h00
theorem chunk005_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 5 0 12 = some ⟨92744885881021186390928906556543291,700410227163098928261154098987498190⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk005_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo3Hi4
