import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 20 12 12 0 12 = some ⟨-8638427423236460212936039626237142044,-4253554478721415639993115828013036351⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk012_00
  exact h00
theorem chunk013_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 20 12 13 0 12 = some ⟨-9498568345251189928671051658911457466,-4742033941596631139281772975172071127⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk013_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo3Hi4
