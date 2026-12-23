import MathProofs.SequentialBernFallSegA3200B3300Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 64 12 44 0 12 = some ⟨-741753109673599901942460016143813040,1593430460688025859469073867989302492⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk044_00
  exact h00
theorem chunk045_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 64 12 45 0 12 = some ⟨-1046577435002485755022559526866898638,1312540111944941374540189293900305337⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk045_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo2Hi4
