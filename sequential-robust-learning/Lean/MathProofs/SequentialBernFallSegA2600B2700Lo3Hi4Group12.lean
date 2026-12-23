import MathProofs.SequentialBernFallSegA2600B2700Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 24 0 12 = some ⟨103228281021925073735454844968311806,483232466844417367602255797116250381⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk024_00
  exact h00
theorem chunk025_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 25 0 12 = some ⟨92449563168009377773332524077510127,441431133975743381865772048124979364⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk025_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo3Hi4
