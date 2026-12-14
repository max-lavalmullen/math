import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk100_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 100 0 12 = some ⟨-154780497539982115649438832776813653381,-75265805312204826815816192243722785823⟩ := by decide +kernel
theorem chunk100_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 100 12 12 = some ⟨-61998658585965173488121965346349404718,-29008110198333415587000734284695011325⟩ := by decide +kernel

theorem row100 : row 100 = some (R 100) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk100_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 100 0 12 12 chunk100_00 h01
  exact h00
theorem chunk101_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 101 0 12 = some ⟨-157381407311791266907898407426928615437,-76370745790514315223034033506538316430⟩ := by decide +kernel
theorem chunk101_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 101 12 12 = some ⟨-64105352200171732091540463342229568221,-29939210750315846260425042165632044790⟩ := by decide +kernel

theorem row101 : row 101 = some (R 101) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk101_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 101 0 12 12 chunk101_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
