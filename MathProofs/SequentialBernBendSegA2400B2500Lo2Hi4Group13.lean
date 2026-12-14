import MathProofs.SequentialBernBendSegA2400B2500Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 26 0 12 = some ⟨-6641854358658425369361722263428849768,-1476877131137594946762446215512139682⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk026_00
  exact h00
theorem chunk027_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 27 0 12 = some ⟨-7223685364375650080238378220291044487,-1721708524663506986370763224132617280⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk027_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
