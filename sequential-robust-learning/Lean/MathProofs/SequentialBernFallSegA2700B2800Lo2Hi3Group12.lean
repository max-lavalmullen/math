import MathProofs.SequentialBernFallSegA2700B2800Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 24 0 12 = some ⟨4360680286733010834243561918068347129,10277472853548258642636416469171651500⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk024_00
  exact h00
theorem chunk025_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 72 12 25 0 12 = some ⟨4413291438209252427934775788399106378,10320854568244966181764788164305736950⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk025_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo2Hi3
