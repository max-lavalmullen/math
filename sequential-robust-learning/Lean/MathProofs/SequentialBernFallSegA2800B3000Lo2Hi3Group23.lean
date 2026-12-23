import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk046_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 46 0 12 = some ⟨3983779152888218163863941056435539747,9323564261796173954647408979448359595⟩ := by decide +kernel

theorem row046 : row 46 = some (R 46) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk046_00
  exact h00
theorem chunk047_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 47 0 12 = some ⟨3882653559443900293847234705771865981,9144787915359519390237010769255447725⟩ := by decide +kernel

theorem row047 : row 47 = some (R 47) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk047_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
