import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk078_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 78 0 12 = some ⟨-75475771246376554522860837103711218085,-32846864814246580523883140184028697191⟩ := by decide +kernel
theorem chunk078_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 78 12 12 = some ⟨-19393788162650309619066676042375749354,-5540114279199120304898720040096088749⟩ := by decide +kernel

theorem row078 : row 78 = some (R 78) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk078_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 78 0 12 12 chunk078_00 h01
  exact h00
theorem chunk079_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 79 0 12 = some ⟨-79364963395390666788605849996791035139,-35331034241352141845306905254690830266⟩ := by decide +kernel
theorem chunk079_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 79 12 12 = some ⟨-21082256268214720536888338144732660471,-6687984990039867253295364795212724524⟩ := by decide +kernel

theorem row079 : row 79 = some (R 79) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk079_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 79 0 12 12 chunk079_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
