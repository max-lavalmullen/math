import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk072_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 72 0 12 = some ⟨-781231624652234428118967730686363483,2610940317650823399094127852369796172⟩ := by decide +kernel

theorem row072 : row 72 = some (R 72) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk072_00
  exact h00
theorem chunk073_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 73 0 12 = some ⟨-1098432944062403012331480856682014985,2308937074956116122414378763010851954⟩ := by decide +kernel

theorem row073 : row 73 = some (R 73) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk073_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
