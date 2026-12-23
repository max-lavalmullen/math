import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk068_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 68 0 12 = some ⟨361867740434761272121290718780649796,3872793596142298355221302452441649225⟩ := by decide +kernel

theorem row068 : row 68 = some (R 68) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk068_00
  exact h00
theorem chunk069_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 69 0 12 = some ⟨99688417485612401960261866814876201,3550865883963874296643763682788576881⟩ := by decide +kernel

theorem row069 : row 69 = some (R 69) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk069_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
