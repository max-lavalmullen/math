import MathProofs.SequentialBernFallSegA3200B3300Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 64 12 16 0 12 = some ⟨1687884080785551066837549774597471868,5900488546659720855750565812564240333⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk016_00
  exact h00
theorem chunk017_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 64 12 17 0 12 = some ⟨1783090708697328988932499315292288855,6070762600873595508131897526289892433⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk017_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo2Hi4
