import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk078_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 78 0 12 = some ⟨-6366593032690902247310853347484701065,-1583330736750569284669747148054578931⟩ := by decide +kernel

theorem row078 : row 78 = some (R 78) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk078_00
  exact h00
theorem chunk079_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 80 12 79 0 12 = some ⟨-6959986374552535705149283461342579608,-1872769641005985310475199956390804562⟩ := by decide +kernel

theorem row079 : row 79 = some (R 79) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk079_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
