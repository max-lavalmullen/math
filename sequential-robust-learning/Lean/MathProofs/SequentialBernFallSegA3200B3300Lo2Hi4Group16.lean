import MathProofs.SequentialBernFallSegA3200B3300Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 64 12 32 0 12 = some ⟨1499803812855964530619800799518996046,5145586200241227490527815143850121601⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk032_00
  exact h00
theorem chunk033_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 64 12 33 0 12 = some ⟨1383023249167666055984772989879043851,4915589905409207964444238129049531480⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk033_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3200B3300Lo2Hi4
