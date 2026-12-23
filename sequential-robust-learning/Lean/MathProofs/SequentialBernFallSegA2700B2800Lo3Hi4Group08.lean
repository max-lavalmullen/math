import MathProofs.SequentialBernFallSegA2700B2800Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 24 12 16 0 12 = some ⟨118713896046755150909017385997478687,710191759237448836111573865657744061⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk016_00
  exact h00
theorem chunk017_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 24 12 17 0 12 = some ⟨102891222712975688573476024080966884,637044439998648292506476934499692247⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk017_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo3Hi4
