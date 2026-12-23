import MathProofs.SequentialBernFallSegA2800B3000Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 4 0 12 = some ⟨62092144247378504000515544332096913,645678820658345991498422305263526439⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk004_00
  exact h00
theorem chunk005_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 5 0 12 = some ⟨94883153670338521555580182304490789,783841323875586640485288701667494712⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk005_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
