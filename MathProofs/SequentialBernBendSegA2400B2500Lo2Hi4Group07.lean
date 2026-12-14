import MathProofs.SequentialBernBendSegA2400B2500Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 14 0 12 = some ⟨-2103461297545144487392232787840397866,1603128985427734385478240468873978861⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk014_00
  exact h00
theorem chunk015_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 15 0 12 = some ⟨-2309579104163963942949429284565077737,1423905332098469684950416813566225178⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk015_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
