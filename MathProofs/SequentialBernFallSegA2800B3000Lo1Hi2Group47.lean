import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk094_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 94 0 12 = some ⟨-135151493305641877992118166450379100111,-66765431162871064906847705868633138373⟩ := by decide +kernel
theorem chunk094_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 94 12 12 = some ⟨-49422481543526523167946562035962178824,-23066121853259056416160093097926648324⟩ := by decide +kernel

theorem row094 : row 94 = some (R 94) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk094_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 94 0 12 12 chunk094_00 h01
  exact h00
theorem chunk095_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 95 0 12 = some ⟨-138721690982417058921679411801205630405,-68545525230506014168733133031360043797⟩ := by decide +kernel
theorem chunk095_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 95 12 12 = some ⟨-51543870409727694749426569282461318428,-24177685553520443791489146237145108408⟩ := by decide +kernel

theorem row095 : row 95 = some (R 95) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk095_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 95 0 12 12 chunk095_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
