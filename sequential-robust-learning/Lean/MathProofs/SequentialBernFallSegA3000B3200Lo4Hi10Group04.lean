import MathProofs.SequentialBernFallSegA3000B3200Lo4Hi10Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo4Hi10
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 10 12 12 8 0 12 = some ⟨30307487265064817152264737570959,16176756249833593935444578327256944⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk008_00
  exact h00
theorem chunk009_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 10 12 12 9 0 12 = some ⟨19650524114662310719043987566992,11641888871203257255951832286975721⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk009_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo4Hi10
