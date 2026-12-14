import MathProofs.SequentialBernBendSegA2500B2600Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 18 0 12 = some ⟨-2354094263496877025472780914601520467,1034266003187620147387156867119411935⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk018_00
  exact h00
theorem chunk019_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 19 0 12 = some ⟨-2600293895779320730351568408360072725,833902863811489782065689534353756280⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk019_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
