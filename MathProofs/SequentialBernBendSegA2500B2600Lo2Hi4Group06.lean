import MathProofs.SequentialBernBendSegA2500B2600Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 12 0 12 = some ⟨-1260599242156799736654882391298836157,1849705748776472697508671509704055503⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk012_00
  exact h00
theorem chunk013_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 13 0 12 = some ⟨-1448137278495958236590750555194803613,1760471150090891160841490331830956141⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk013_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
