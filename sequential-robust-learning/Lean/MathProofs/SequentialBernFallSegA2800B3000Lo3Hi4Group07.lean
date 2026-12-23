import MathProofs.SequentialBernFallSegA2800B3000Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 14 0 12 = some ⟨229533269945615881942120621491373342,1049378471466510223036251750129649696⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk014_00
  exact h00
theorem chunk015_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 15 0 12 = some ⟨222051821530002545950004386630676904,1021672367163842935788463147069008728⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk015_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
