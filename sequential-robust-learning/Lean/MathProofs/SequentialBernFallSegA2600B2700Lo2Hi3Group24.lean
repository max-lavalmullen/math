import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk048_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 48 0 12 = some ⟨3267633679686662145692737248396924492,7603860341061597660426868210052059347⟩ := by decide +kernel

theorem row048 : row 48 = some (R 48) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk048_00
  exact h00
theorem chunk049_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 49 0 12 = some ⟨3113384583473111755943796168362474609,7371885172901894216236315322093776159⟩ := by decide +kernel

theorem row049 : row 49 = some (R 49) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk049_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
