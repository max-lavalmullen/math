import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 14 0 12 = some ⟨4822079856268327620624440622107307711,10107441281083953882642921707608474375⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 14 12 12 = some ⟨3896191659103870408186876703248100621,8622892936327516532942668435161500880⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk014_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 14 0 12 12 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 15 0 12 = some ⟨5701539878358332848908143782873540729,11872546814133029348015665814154441703⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 15 12 12 = some ⟨4542464509572511492245271799468470865,10000707274005922900275105296370406897⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk015_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 15 0 12 12 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
