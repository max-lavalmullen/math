import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk076_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 76 0 12 = some ⟨-5272079384009119633894103798563306657,-1010247598556781207078009006105310532⟩ := by decide +kernel

theorem row076 : row 76 = some (R 76) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk076_00
  exact h00
theorem chunk077_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 77 0 12 = some ⟨-5822776652481644859077578543925507556,-1297341597140940998631005401681508143⟩ := by decide +kernel

theorem row077 : row 77 = some (R 77) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk077_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
