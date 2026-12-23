import MathProofs.SequentialBernFallSegA3200B3300Lo4Hi10Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo4Hi10
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 10 12 12 8 0 12 = some ⟨40321802280062266396191516414123,17316889587687909876073188727303632⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk008_00
  exact h00
theorem chunk009_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 10 12 12 9 0 12 = some ⟨25635753791702404805118360761682,12199755726310654301408640710386299⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk009_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo4Hi10
