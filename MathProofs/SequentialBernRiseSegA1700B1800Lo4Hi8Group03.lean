import MathProofs.SequentialBernRiseSegA1700B1800Lo4Hi8Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiseSegA1700B1800Lo4Hi8
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 6 0 12 = some ⟨-3430945100101588298378593886929702,-3388091693344809437468197264595⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk006_00
  exact h00
theorem chunk007_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 7 0 12 = some ⟨-2379959896061356045640073548559483,-2020601153660477326016755515167⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk007_00
  exact h00

end MathProofs.SequentialRobustLearning.BernRiseSegA1700B1800Lo4Hi8
