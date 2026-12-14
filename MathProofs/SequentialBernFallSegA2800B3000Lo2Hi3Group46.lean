import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk092_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 92 0 12 = some ⟨-8649257281573849933322310520587941575,-2316020169068672053728810079957139643⟩ := by decide +kernel

theorem row092 : row 92 = some (R 92) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk092_00
  exact h00
theorem chunk093_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 93 0 12 = some ⟨-9133969723720433917105276382279317629,-2503927387277533264858340622831709912⟩ := by decide +kernel

theorem row093 : row 93 = some (R 93) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk093_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
