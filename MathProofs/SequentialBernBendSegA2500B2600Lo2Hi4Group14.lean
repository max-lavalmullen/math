import MathProofs.SequentialBernBendSegA2500B2600Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 28 0 12 = some ⟨-5902345154013885111251981756517831758,-1408429111505383207656808176015176628⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk028_00
  exact h00
theorem chunk029_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 29 0 12 = some ⟨-6334074102340028046934941495052555159,-1647658520877687377600338043998045225⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk029_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
