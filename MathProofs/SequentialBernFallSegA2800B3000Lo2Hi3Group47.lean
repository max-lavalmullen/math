import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk094_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 94 0 12 = some ⟨-9616056532498496206571599177712900931,-2668855596814163363382021299332527829⟩ := by decide +kernel

theorem row094 : row 94 = some (R 94) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk094_00
  exact h00
theorem chunk095_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 95 0 12 = some ⟨-10094821591300909660847649952825773902,-2852479488630017202943478635572966306⟩ := by decide +kernel

theorem row095 : row 95 = some (R 95) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk095_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
