import MathProofs.SequentialBernFallSegA2700B2800Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 44 0 12 = some ⟨2834201107657245177640428164551017748,7065052924436567062050421839676082496⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk044_00
  exact h00
theorem chunk045_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 45 0 12 = some ⟨2645661108439228359818705619746468926,6755116427017371192992225820341173121⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk045_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
