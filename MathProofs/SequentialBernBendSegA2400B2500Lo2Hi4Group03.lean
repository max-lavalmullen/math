import MathProofs.SequentialBernBendSegA2400B2500Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 6 0 12 = some ⟨25795461680566002936727256751730230,2296349492032845407484688429747135868⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk006_00
  exact h00
theorem chunk007_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 7 0 12 = some ⟨-254028014099251872761833186059165913,2383506171862055095932808378533330549⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk007_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
