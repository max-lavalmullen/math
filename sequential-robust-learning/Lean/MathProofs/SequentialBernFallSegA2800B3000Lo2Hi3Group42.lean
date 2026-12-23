import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk084_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 84 0 12 = some ⟨-5141937845266274737814270072310491311,-652400110971790281922595049776807781⟩ := by decide +kernel

theorem row084 : row 84 = some (R 84) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk084_00
  exact h00
theorem chunk085_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 85 0 12 = some ⟨-5570668386156718348973641745202649113,-879522728514549833896347121249628931⟩ := by decide +kernel

theorem row085 : row 85 = some (R 85) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk085_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
