import MathProofs.SequentialBernFallSegA2800B3000Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 30 0 12 = some ⟨23784491687145899305503086883240670,225364303909078451740710335397273143⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk030_00
  exact h00
theorem chunk031_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 31 0 12 = some ⟨14209284223204438868953579244238865,185042834699868834277876598678498613⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk031_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
