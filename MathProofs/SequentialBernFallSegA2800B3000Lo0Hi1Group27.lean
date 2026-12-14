import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk054_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 54 0 12 = some ⟨-17831272841300047775481103044399535410,-2036646260020512847319897605733122397⟩ := by decide +kernel
theorem chunk054_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 54 12 12 = some ⟨-73203833349549300209672209504310390073,-19790409805911812769676291570563666040⟩ := by decide +kernel
theorem chunk054_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 54 24 12 = some ⟨-99655640887072151836243006654914659419,-37292657833242730401164241592030464232⟩ := by decide +kernel

theorem row054 : row 54 = some (R 54) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk054_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 54 12 12 12 chunk054_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 54 0 12 24 chunk054_00 h01
  exact h00
theorem chunk055_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 55 0 12 = some ⟨-18956301930782847411015662232099774107,-2477072144331841638604347699733039981⟩ := by decide +kernel
theorem chunk055_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 55 12 12 = some ⟨-77897622069969162146816538314520766911,-22303169942565466230591499310747499850⟩ := by decide +kernel
theorem chunk055_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 55 24 12 = some ⟨-105982056037066561929085976262354413692,-41388641447173015386899884944449437910⟩ := by decide +kernel

theorem row055 : row 55 = some (R 55) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk055_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 55 12 12 12 chunk055_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 55 0 12 24 chunk055_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
