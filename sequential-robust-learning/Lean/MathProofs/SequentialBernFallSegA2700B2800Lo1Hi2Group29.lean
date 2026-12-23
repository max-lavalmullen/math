import MathProofs.SequentialBernFallSegA2700B2800Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk058_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 58 0 12 = some ⟨-77256128310177194959583427731348758737,-38153871840596734064371950034577568936⟩ := by decide +kernel
theorem chunk058_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 58 12 12 = some ⟨-18295238183653507876486195627543823466,-6305485427969750759661010009357892831⟩ := by decide +kernel

theorem row058 : row 58 = some (R 58) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk058_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 58 0 12 12 chunk058_00 h01
  exact h00
theorem chunk059_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 59 0 12 = some ⟨-83134138473754568094996541831527810407,-42272177969856637203255077686066221974⟩ := by decide +kernel
theorem chunk059_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 59 12 12 = some ⟨-20755552080614831407253953636244926629,-8008582652095443529075652412769349936⟩ := by decide +kernel

theorem row059 : row 59 = some (R 59) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk059_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 59 0 12 12 chunk059_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
