import MathProofs.SequentialBernFallSegA2700B2800Lo4Hi9Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo4Hi9
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 12 12 2 0 12 = some ⟨47444629773810146217085605117077,24689050325192357301783825085869662⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk002_00
  exact h00
theorem chunk003_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 12 12 3 0 12 = some ⟨93627048028848187191867509185873,23697659980189021045700276293448913⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk003_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo4Hi9
