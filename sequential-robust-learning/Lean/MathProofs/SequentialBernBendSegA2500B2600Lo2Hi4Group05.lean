import MathProofs.SequentialBernBendSegA2500B2600Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 10 0 12 = some ⟨-817249995778160306444786917270068948,1992639251036564246638125745388900952⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk010_00
  exact h00
theorem chunk011_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 36 12 11 0 12 = some ⟨-1051187855767053776102311954911323402,1924699684141129351003754216413344938⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk011_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo2Hi4
