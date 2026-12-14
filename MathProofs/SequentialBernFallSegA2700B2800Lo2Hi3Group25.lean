import MathProofs.SequentialBernFallSegA2700B2800Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk050_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 50 0 12 = some ⟨1566071363746002675089322208845232857,5025064235870017117502142436139566235⟩ := by decide +kernel

theorem row050 : row 50 = some (R 50) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk050_00
  exact h00
theorem chunk051_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 51 0 12 = some ⟨1314965627252812357638469560233186427,4636252640488512027212785451205868130⟩ := by decide +kernel

theorem row051 : row 51 = some (R 51) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk051_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
