import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk096_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 96 0 12 = some ⟨-134240486386853010950943041919580805449,-78628009779346132236879652862509661296⟩ := by decide +kernel
theorem chunk096_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 96 12 12 = some ⟨-41809150312493669023449097232899938202,-22340200601454573515564692340705220769⟩ := by decide +kernel

theorem row096 : row 96 = some (R 96) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk096_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 96 0 12 12 chunk096_00 h01
  exact h00
theorem chunk097_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 97 0 12 = some ⟨-138895014241984945399436673989083411859,-81599572818501461551728767284747090289⟩ := by decide +kernel
theorem chunk097_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 97 12 12 = some ⟨-44079461324924313083502993920164544432,-23766295229496832627186615959612685996⟩ := by decide +kernel

theorem row097 : row 97 = some (R 97) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk097_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 97 0 12 12 chunk097_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
