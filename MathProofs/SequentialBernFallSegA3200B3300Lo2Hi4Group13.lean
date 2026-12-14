import MathProofs.SequentialBernFallSegA3200B3300Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 64 12 26 0 12 = some ⟨1972911580932582487554696406599918882,6165373643119780860386258770230191315⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk026_00
  exact h00
theorem chunk027_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 64 12 27 0 12 = some ⟨1924500627364360150176254601886005551,6036577365593789157669295530917247964⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk027_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo2Hi4
