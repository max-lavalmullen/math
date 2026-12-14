import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk074_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 74 0 12 = some ⟨-1420626017508596287615166288144204597,2002051478489921170199251985366208439⟩ := by decide +kernel

theorem row074 : row 74 = some (R 74) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk074_00
  exact h00
theorem chunk075_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 75 0 12 = some ⟨-1749648665451167117159708726875964574,1707513249760601329254355980648653912⟩ := by decide +kernel

theorem row075 : row 75 = some (R 75) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk075_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
