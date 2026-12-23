import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk082_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 82 0 12 = some ⟨-4357072259831970048272672821525755112,-169419659553912926804198245407125060⟩ := by decide +kernel

theorem row082 : row 82 = some (R 82) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk082_00
  exact h00
theorem chunk083_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 83 0 12 = some ⟨-4753621556772553741023900034170692854,-415645616377880211612195092670274752⟩ := by decide +kernel

theorem row083 : row 83 = some (R 83) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk083_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
