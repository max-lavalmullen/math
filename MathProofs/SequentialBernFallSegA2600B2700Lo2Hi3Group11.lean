import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 22 0 12 = some ⟨3910386298790026675396114528143109091,9477885052946152155177457588114591927⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk022_00
  exact h00
theorem chunk023_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 23 0 12 = some ⟨4040291215518991143833587005334183425,9714412053864616069992984552111976281⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk023_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
