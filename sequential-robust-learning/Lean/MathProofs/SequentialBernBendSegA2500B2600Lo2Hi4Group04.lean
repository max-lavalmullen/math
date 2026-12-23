import MathProofs.SequentialBernBendSegA2500B2600Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 8 0 12 = some ⟨-292784065827406392357072836264661525,2060283938098660391855610535359016659⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk008_00
  exact h00
theorem chunk009_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 9 0 12 = some ⟨-559735898793263632634473199785546170,2041413104171399702118677254305648344⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk009_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
