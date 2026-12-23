import MathProofs.SequentialBendSegA1900B2000Lo4Hi8Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BendSegA1900B2000Lo4Hi8
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 6 0 12 = some ⟨-204777638238586310459544491554265,11353560942530002328780421245076363⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk006_00
  exact h00
theorem chunk007_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 7 0 12 = some ⟨-32335922893659118385939143181205,8085697110752126988962649452206910⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk007_00
  exact h00

end MathProofs.SequentialRobustLearning.BendSegA1900B2000Lo4Hi8
