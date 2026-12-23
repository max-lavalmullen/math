import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk056_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 56 0 12 = some ⟨-8885354991699064224625827753340745390,-935849531040637535383962184077850720⟩ := by decide +kernel
theorem chunk056_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 56 12 12 = some ⟨-42253777999627009800302710224589556868,-12295857200950624465491381595171915787⟩ := by decide +kernel
theorem chunk056_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 56 24 12 = some ⟨-77197456318521233509730900703874308372,-30868174948755316968557810452363685682⟩ := by decide +kernel
theorem chunk056_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 56 36 12 = some ⟨-87004397064014837246057022176742203214,-40532567963423475069269482562431275313⟩ := by decide +kernel

theorem row056 : row 56 = some (R 56) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk056_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 56 24 12 12 chunk056_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 56 12 12 24 chunk056_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 56 0 12 36 chunk056_00 h01
  exact h00
theorem chunk057_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 57 0 12 = some ⟨-9619692521428744790653916294542725475,-1288541359236606344961107370036031610⟩ := by decide +kernel
theorem chunk057_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 57 12 12 = some ⟨-46252009473052722203391020985420463821,-14573485656756223780212525557498853767⟩ := by decide +kernel
theorem chunk057_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 57 24 12 = some ⟨-84092120077391753639320974098389716440,-35469213068261828355621682210519616367⟩ := by decide +kernel
theorem chunk057_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 57 36 12 = some ⟨-94866624000144626746131900927542279728,-46213458780710751797232311300841742279⟩ := by decide +kernel

theorem row057 : row 57 = some (R 57) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk057_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 57 24 12 12 chunk057_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 57 12 12 24 chunk057_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 57 0 12 36 chunk057_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
