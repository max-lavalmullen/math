import MathProofs.SequentialBernFallSegA3300B3400Lo4Hi10Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3300B3400Lo4Hi10
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 10 8 12 4 0 12 = some ⟨36485221146091430794079940987602,62180184124050115140412960647263421⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk004_00
  exact h00
theorem chunk005_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 10 8 12 5 0 12 = some ⟨21740495240153037560910377376156,41427383949738623595255525701741289⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk005_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3300B3400Lo4Hi10
