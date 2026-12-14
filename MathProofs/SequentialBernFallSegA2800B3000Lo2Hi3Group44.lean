import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk088_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 88 0 12 = some ⟨-6894097320354001733087368602017149660,-1527418915389680046429776900390190294⟩ := by decide +kernel

theorem row088 : row 88 = some (R 88) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk088_00
  exact h00
theorem chunk089_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 89 0 12 = some ⟨-7318292103549179653360411939039664275,-1730244924686333437447889363238171480⟩ := by decide +kernel

theorem row089 : row 89 = some (R 89) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk089_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
