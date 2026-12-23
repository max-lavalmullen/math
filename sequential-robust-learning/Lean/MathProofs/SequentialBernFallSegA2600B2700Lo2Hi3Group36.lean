import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk072_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 72 0 12 = some ⟨-3270769786174278401252818098900747078,173857897098986750005757478891028226⟩ := by decide +kernel

theorem row072 : row 72 = some (R 72) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk072_00
  exact h00
theorem chunk073_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 73 0 12 = some ⟨-3731008938801680531282221552241410284,-133799135958434965848221396120303908⟩ := by decide +kernel

theorem row073 : row 73 = some (R 73) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk073_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
