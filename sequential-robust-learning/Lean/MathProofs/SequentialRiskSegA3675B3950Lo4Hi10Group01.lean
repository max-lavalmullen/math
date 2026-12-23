import MathProofs.SequentialRiskSegA3675B3950Lo4Hi10Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskSegA3675B3950Lo4Hi10
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 10 8 12 2 0 12 = some ⟨96264087384990464971497002218883,90749231913639017492234156989853314⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk002_00
  exact h00
theorem chunk003_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 10 8 12 3 0 12 = some ⟨88232969087485521966669911976286,85995856942048128919459519904420416⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk003_00
  exact h00

end MathProofs.SequentialRobustLearning.RiskSegA3675B3950Lo4Hi10
