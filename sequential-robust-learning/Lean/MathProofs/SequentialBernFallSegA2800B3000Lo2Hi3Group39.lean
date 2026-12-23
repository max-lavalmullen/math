import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk078_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 78 0 12 = some ⟨-2818442480632783416650663844110882206,863014059036459313337067116047004526⟩ := by decide +kernel

theorem row078 : row 78 = some (R 78) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk078_00
  exact h00
theorem chunk079_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 79 0 12 = some ⟨-3168929411628355040556428471365637785,595215384508032508655035724030330566⟩ := by decide +kernel

theorem row079 : row 79 = some (R 79) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk079_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
