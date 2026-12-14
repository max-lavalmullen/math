import MathProofs.SequentialBernBendSegA2000B2200Lo4Hi9Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2000B2200Lo4Hi9
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 8 12 2 0 12 = some ⟨-2280127200111343030641977287643055,35736904403057091878000923042072481⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk002_00
  exact h00
theorem chunk003_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 8 12 3 0 12 = some ⟨-135753564416971514619205651813946,32809199541312326680255453609465200⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk003_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2000B2200Lo4Hi9
