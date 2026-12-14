import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk098_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 98 0 12 = some ⟨-143436236740181372751980961881228355713,-84569388723728722298051394921028632926⟩ := by decide +kernel
theorem chunk098_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 98 12 12 = some ⟨-46428863701909620872955810205316093643,-25198495621201497643396792179389099158⟩ := by decide +kernel

theorem row098 : row 98 = some (R 98) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk098_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 98 0 12 12 chunk098_00 h01
  exact h00
theorem chunk099_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 99 0 12 = some ⟨-147820619194825068605249728043568997369,-87096341759211478666038336981056720463⟩ := by decide +kernel
theorem chunk099_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 99 12 12 = some ⟨-48724890601571547126011232533159873341,-26501776475863316762047530850813760899⟩ := by decide +kernel

theorem row099 : row 99 = some (R 99) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk099_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 99 0 12 12 chunk099_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
