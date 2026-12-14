import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk074_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 74 0 12 = some ⟨-4228195903720782235785948601228393450,-425956196207796539670608360080761628⟩ := by decide +kernel

theorem row074 : row 74 = some (R 74) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk074_00
  exact h00
theorem chunk075_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 75 0 12 = some ⟨-4746642588011540976027081656403396058,-719559277818589210236289113655602705⟩ := by decide +kernel

theorem row075 : row 75 = some (R 75) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk075_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
