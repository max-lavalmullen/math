import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk048_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 48 0 12 = some ⟨3795242295380498147874203068610527146,8983908359859263530922692383185126271⟩ := by decide +kernel

theorem row048 : row 48 = some (R 48) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk048_00
  exact h00
theorem chunk049_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 49 0 12 = some ⟨3698967144908112371972640105122374080,8775778541606781351049000904241515017⟩ := by decide +kernel

theorem row049 : row 49 = some (R 49) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk049_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
