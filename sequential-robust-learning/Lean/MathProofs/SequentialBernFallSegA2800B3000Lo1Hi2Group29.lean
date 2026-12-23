import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk058_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 58 0 12 = some ⟨-5885621872636259589976771233509789516,18892425824951425370253223273444033876⟩ := by decide +kernel
theorem chunk058_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 58 12 12 = some ⟨6344196011344141761036439695687468247,18003701892084037687750758956366725330⟩ := by decide +kernel

theorem row058 : row 58 = some (R 58) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk058_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 58 0 12 12 chunk058_00 h01
  exact h00
theorem chunk059_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 59 0 12 = some ⟨-8786461069217081184817834781517768921,16366470059582554205088827934917053424⟩ := by decide +kernel
theorem chunk059_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 59 12 12 = some ⟨5494196241480117099247200440019451881,16921804494557234754632851176655811406⟩ := by decide +kernel

theorem row059 : row 59 = some (R 59) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk059_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 59 0 12 12 chunk059_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
