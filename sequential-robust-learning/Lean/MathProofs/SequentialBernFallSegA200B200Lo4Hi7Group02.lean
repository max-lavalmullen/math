import MathProofs.SequentialBernFallSegA200B200Lo4Hi7Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo4Hi7
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 7 8 12 4 0 12 = some ⟨-130050412742798325293966426247960833,-14138065152059682082066510859415707⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk004_00
  exact h00
theorem chunk005_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 7 8 12 5 0 12 = some ⟨-152142792141643657160145127277281033,-18065856781292144865777659040468704⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk005_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo4Hi7
