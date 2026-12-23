import MathProofs.SequentialBernBendSegA2000B2200Lo4Hi9Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2000B2200Lo4Hi9
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 8 12 6 0 12 = some ⟨3388289515329999486881650903975,15376003293455187190373071560687728⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk006_00
  exact h00
theorem chunk007_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 8 12 7 0 12 = some ⟨1900232977193649021678153723980,11047664554812682329580580410480684⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk007_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2000B2200Lo4Hi9
