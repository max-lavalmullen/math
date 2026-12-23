import MathProofs.SequentialBernFallSegA2700B2800Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 24 12 10 0 12 = some ⟨191773983921919139251050040871949019,1059254089229214739601396907692255792⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk010_00
  exact h00
theorem chunk011_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 24 12 11 0 12 = some ⟨185498131762302567670232778439804733,1023269566299075579813982254936675691⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk011_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo3Hi4
