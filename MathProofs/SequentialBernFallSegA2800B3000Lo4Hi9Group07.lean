import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo4Hi9
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 16 12 14 0 12 = some ⟨21662545496863929639792878927496,4398917466850826141592781559051267⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk014_00
  exact h00
theorem chunk015_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 16 12 15 0 12 = some ⟨14814059079881244573209021397528,3363677464413491408925976594406292⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk015_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo4Hi9
