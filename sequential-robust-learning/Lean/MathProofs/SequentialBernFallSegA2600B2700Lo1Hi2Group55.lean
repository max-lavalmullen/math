import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk110_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 110 0 12 = some ⟨-193098063107813039226445222035460598879,-114060397984774150246336574697484162001⟩ := by decide +kernel
theorem chunk110_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 110 12 12 = some ⟨-76574669925252671933082128085655392091,-42470206720028133644725150525356794064⟩ := by decide +kernel

theorem row110 : row 110 = some (R 110) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk110_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 110 0 12 12 chunk110_00 h01
  exact h00
theorem chunk111_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 111 0 12 = some ⟨-196676460658156588759119419252753510545,-115964215201084436836691540484911626999⟩ := by decide +kernel
theorem chunk111_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 111 12 12 = some ⟨-79278460881286992838887319400638807632,-43913357482206882430040981760267270211⟩ := by decide +kernel

theorem row111 : row 111 = some (R 111) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk111_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 111 0 12 12 chunk111_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
