import MathProofs.SequentialBernFallSegA2700B2800Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 20 0 12 = some ⟨3919197737938248113672193005110683768,9754987351552014269976726076025062726⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk020_00
  exact h00
theorem chunk021_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 21 0 12 = some ⟨4069494519311091062899776383979463714,9947537456331112048825242585164702677⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk021_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
