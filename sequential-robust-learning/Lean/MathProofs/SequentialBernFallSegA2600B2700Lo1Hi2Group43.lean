import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk086_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 86 0 12 = some ⟨-89086982877756082778110062456559475399,-48025480198096885842475110123967386582⟩ := by decide +kernel
theorem chunk086_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 86 12 12 = some ⟨-21583996505602692035334097647373771185,-9058012778879110948357023124758049081⟩ := by decide +kernel

theorem row086 : row 86 = some (R 86) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk086_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 86 0 12 12 chunk086_00 h01
  exact h00
theorem chunk087_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 87 0 12 = some ⟨-93633706045917816256032985447703428207,-51228946730111586563579396911755664459⟩ := by decide +kernel
theorem chunk087_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 87 12 12 = some ⟨-23450500812143788738098873811758379293,-10352363250086582145823601428650046203⟩ := by decide +kernel

theorem row087 : row 87 = some (R 87) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk087_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 87 0 12 12 chunk087_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
