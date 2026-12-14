import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 20 12 18 0 12 = some ⟨-12645243826005700973112141758882509567,-6596334497996344749151464213622052759⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk018_00
  exact h00
theorem chunk019_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 20 12 19 0 12 = some ⟨-13056125135062982247994070125542583392,-6842205147399813178492640766205128515⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk019_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo3Hi4
