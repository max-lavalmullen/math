import MathProofs.SequentialBernFallSegA2800B3000Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk080_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 80 0 12 = some ⟨-3560257878137974989329377047100283685,327929634201792611358358129521959244⟩ := by decide +kernel

theorem row080 : row 80 = some (R 80) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk080_00
  exact h00
theorem chunk081_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 96 12 81 0 12 = some ⟨-3945457307611189583526264969602531301,74160788870355743712303397082608377⟩ := by decide +kernel

theorem row081 : row 81 = some (R 81) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk081_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo2Hi3
