import MathProofs.SequentialBernFallSegA2700B2800Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 6 0 12 = some ⟨438067953599070667684537785817866355,1703898131110782990711738728682290571⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk006_00
  exact h00
theorem chunk007_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 7 0 12 = some ⟨648181211246500436019362063227774519,2331232279528815445583808195670614718⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk007_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
