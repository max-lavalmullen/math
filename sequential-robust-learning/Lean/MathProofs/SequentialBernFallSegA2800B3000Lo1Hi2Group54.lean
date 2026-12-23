import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk108_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 108 0 12 = some ⟨-174811878846620226130167172065245541518,-81930325598592783128142564065214502488⟩ := by decide +kernel
theorem chunk108_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 108 12 12 = some ⟨-79087384737001849891123106774500427907,-36001701039879770786373004791896550146⟩ := by decide +kernel

theorem row108 : row 108 = some (R 108) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk108_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 108 0 12 12 chunk108_00 h01
  exact h00
theorem chunk109_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 109 0 12 = some ⟨-176886795096291883936095500548492287903,-82342988857468726139173889385277187554⟩ := by decide +kernel
theorem chunk109_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 109 12 12 = some ⟨-81160797181571174178492791234960812585,-36835073245827409318392931375914932480⟩ := by decide +kernel

theorem row109 : row 109 = some (R 109) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk109_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 109 0 12 12 chunk109_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
