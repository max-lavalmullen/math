import MathProofs.SequentialBernFallSegA2600B2700Lo4Hi9Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo4Hi9
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 12 12 8 0 12 = some ⟨31759877157795695293265114645021,9153445514909899080532643326698892⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk008_00
  exact h00
theorem chunk009_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 12 12 9 0 12 = some ⟨21520432944827096154427313011443,6917213908848031940294351267416893⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk009_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo4Hi9
