import MathProofs.SequentialBernBendSegA2400B2500Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 8 0 12 = some ⟨-591793860880836991713167718176705042,2363292348684746438882405240112093904⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk008_00
  exact h00
theorem chunk009_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 9 0 12 = some ⟨-915931896861746520193576922446365297,2285390771643257296214049134477906800⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk009_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
