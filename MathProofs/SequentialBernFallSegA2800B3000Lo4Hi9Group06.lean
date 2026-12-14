import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo4Hi9
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 16 12 12 0 12 = some ⟨41790655628068570553429813723831,7246953137432906561134248698741310⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk012_00
  exact h00
theorem chunk013_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 16 12 13 0 12 = some ⟨30500955106655203544300318201907,5695078490807237659892814001429324⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk013_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo4Hi9
