import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk080_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 80 0 12 = some ⟨-63184962815061150707742898818733180875,-29404828554599502831823745488224461949⟩ := by decide +kernel
theorem chunk080_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 80 12 12 = some ⟨-11384283171438333774767238744618782151,-1519809476591972313567071242812397512⟩ := by decide +kernel

theorem row080 : row 80 = some (R 80) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk080_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 80 0 12 12 chunk080_00 h01
  exact h00
theorem chunk081_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 81 0 12 = some ⟨-67405073823067444565708659581798111315,-32471990056085874503190351202250203677⟩ := by decide +kernel
theorem chunk081_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 81 12 12 = some ⟨-12947844672779030011326178630710606410,-2773213814318814130371158141714579021⟩ := by decide +kernel

theorem row081 : row 81 = some (R 81) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk081_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 81 0 12 12 chunk081_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
