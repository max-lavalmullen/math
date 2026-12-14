import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 38 0 12 = some ⟨-15307274950758573071009138209409715854,-1646387388798777602938267276105369718⟩ := by decide +kernel
theorem chunk038_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 38 12 12 = some ⟨-64035978525263024792313777561483859213,-18324233140240749113514393734413938008⟩ := by decide +kernel
theorem chunk038_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 38 24 12 = some ⟨-88888324784869848628385549677726791394,-34929018171387907587302235957751859164⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk038_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 38 12 12 12 chunk038_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 38 0 12 24 chunk038_00 h01
  exact h00
theorem chunk039_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 39 0 12 = some ⟨-17156554983851271032934262678692133862,-2381100930679547813954122633297948102⟩ := by decide +kernel
theorem chunk039_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 39 12 12 = some ⟨-71512274110164503184385418620675333823,-22838207390582783621102515493042908271⟩ := by decide +kernel
theorem chunk039_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 39 24 12 = some ⟨-99230708729919439668209538063219074511,-42015842609891796873022267351619404324⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk039_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 39 12 12 12 chunk039_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 39 0 12 24 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
