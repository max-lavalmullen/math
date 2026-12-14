import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 20 12 16 0 12 = some ⟨-11611190768649902008840020136464324119,-5986190333328112793312562803300818899⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk016_00
  exact h00
theorem chunk017_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 20 12 17 0 12 = some ⟨-12177804445093283063334838770700712128,-6317718204248067237493223396534605378⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk017_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo3Hi4
