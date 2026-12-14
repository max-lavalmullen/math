import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk068_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 68 0 12 = some ⟨-1532978707472491105580795889450623980,1438319326280139407318570485944020714⟩ := by decide +kernel

theorem row068 : row 68 = some (R 68) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk068_00
  exact h00
theorem chunk069_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 69 0 12 = some ⟨-1947328576291460282103138390889035159,1113005821112151022975773370802230341⟩ := by decide +kernel

theorem row069 : row 69 = some (R 69) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk069_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
