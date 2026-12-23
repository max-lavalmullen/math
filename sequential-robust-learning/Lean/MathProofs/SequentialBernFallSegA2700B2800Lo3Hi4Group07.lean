import MathProofs.SequentialBernFallSegA2700B2800Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 24 12 14 0 12 = some ⟨148177391748879544135878341246459933,851207805028714068802794321395521345⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk014_00
  exact h00
theorem chunk015_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 24 12 15 0 12 = some ⟨133682896547275139335191414640080445,782330860229800983155652393105008427⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk015_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo3Hi4
