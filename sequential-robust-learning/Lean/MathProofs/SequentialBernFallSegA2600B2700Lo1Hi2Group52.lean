import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk104_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 104 0 12 = some ⟨-169377236305057941022125692858183238407,-100327868576277055942787359199315953967⟩ := by decide +kernel
theorem chunk104_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 104 12 12 = some ⟨-60858685962500540518352412055355200022,-33677678545075469703072532815403047601⟩ := by decide +kernel

theorem row104 : row 104 = some (R 104) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk104_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 104 0 12 12 chunk104_00 h01
  exact h00
theorem chunk105_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 105 0 12 = some ⟨-173216712291652199682586214998532257764,-102744145939485798955884609796880564402⟩ := by decide +kernel
theorem chunk105_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 105 12 12 = some ⟨-63200563809216296820473329476670237799,-35090504474013797234075927510240903995⟩ := by decide +kernel

theorem row105 : row 105 = some (R 105) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk105_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 105 0 12 12 chunk105_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
