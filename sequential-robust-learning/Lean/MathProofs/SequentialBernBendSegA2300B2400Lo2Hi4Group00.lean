import MathProofs.SequentialBernBendSegA2300B2400Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2300B2400Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 20 12 0 0 12 = some ⟨0,120364985010474823886921343140012073⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk000_00
  exact h00
theorem chunk001_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 20 12 1 0 12 = some ⟨19517423746785903533359101239040985,872596018577196693608766932335373358⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk001_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2300B2400Lo2Hi4
