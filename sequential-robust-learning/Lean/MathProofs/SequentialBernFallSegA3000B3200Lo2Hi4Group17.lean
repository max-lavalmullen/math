import MathProofs.SequentialBernFallSegA3000B3200Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 34 0 12 = some ⟨-1339030187348432128636734287561909298,2667992110871177813498983131789899637⟩ := by decide +kernel
theorem chunk034_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 34 12 12 = some ⟨141325751031405696233442126595497630,553515685485152448481787901784358025⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk034_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 34 0 12 12 chunk034_00 h01
  exact h00
theorem chunk035_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 35 0 12 = some ⟨-2068651104885219108541079931517300917,1994293992410313476670314041823249557⟩ := by decide +kernel
theorem chunk035_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 35 12 12 = some ⟨127391897764055744404816231719915294,511573435105778816758967569962675838⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk035_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 35 0 12 12 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
