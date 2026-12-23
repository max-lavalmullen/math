import MathProofs.SequentialBernBendSegA2400B2500Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 20 0 12 = some ⟨-3761144039621574272902988465850832875,220239512289215696236175536754687295⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk020_00
  exact h00
theorem chunk021_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 32 12 21 0 12 = some ⟨-4191596833665037208942517452003915393,-51477827372393920296965647755194782⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk021_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2400B2500Lo2Hi4
