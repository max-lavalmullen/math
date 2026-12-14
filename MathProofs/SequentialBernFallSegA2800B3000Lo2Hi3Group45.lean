import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk090_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 90 0 12 = some ⟨-7758057183980397161919237626152277383,-1925735373940162994728878314570344753⟩ := by decide +kernel

theorem row090 : row 90 = some (R 90) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk090_00
  exact h00
theorem chunk091_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 91 0 12 = some ⟨-8230594632723360606214124226135043637,-2131844639616605163723209917351319790⟩ := by decide +kernel

theorem row091 : row 91 = some (R 91) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk091_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
