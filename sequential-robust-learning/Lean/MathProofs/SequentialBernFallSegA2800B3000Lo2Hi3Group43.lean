import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk086_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 86 0 12 = some ⟨-6005342158624750406992333274660648679,-1105520632519199965126942591291034305⟩ := by decide +kernel

theorem row086 : row 86 = some (R 86) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk086_00
  exact h00
theorem chunk087_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 87 0 12 = some ⟨-6450277249823097287603638945239386719,-1314377220777850536471304838473244211⟩ := by decide +kernel

theorem row087 : row 87 = some (R 87) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk087_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
