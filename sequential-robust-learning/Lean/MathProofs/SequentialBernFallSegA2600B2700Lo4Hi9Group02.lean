import MathProofs.SequentialBernFallSegA2600B2700Lo4Hi9Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo4Hi9
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 12 12 4 0 12 = some ⟨90629048898865946524630074655037,20300522956343724799282874798155027⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk004_00
  exact h00
theorem chunk005_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 12 12 5 0 12 = some ⟨79051101717619784421664391326114,17768914138087748718136976240868683⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk005_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo4Hi9
