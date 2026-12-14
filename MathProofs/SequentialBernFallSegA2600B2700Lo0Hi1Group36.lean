import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk072_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 72 0 12 = some ⟨-17941966504660711523241745212026092043,-5664660580828865240856258486794411605⟩ := by decide +kernel
theorem chunk072_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 72 12 12 = some ⟨-88505325970409932273690103888485645541,-41696137770879752488930148876959745420⟩ := by decide +kernel
theorem chunk072_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 72 24 12 = some ⟨-161471604449546368006080889086733458824,-89824732391941576566563371836851867697⟩ := by decide +kernel
theorem chunk072_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 72 36 12 = some ⟨-194221781171229415135347171035056089209,-116966094568232901543245738411789815228⟩ := by decide +kernel

theorem row072 : row 72 = some (R 72) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk072_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 72 24 12 12 chunk072_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 72 12 12 24 chunk072_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 72 0 12 36 chunk072_00 h01
  exact h00
theorem chunk073_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 73 0 12 = some ⟨-18119343352850175828941704923238157103,-5834543751793898401968817729599947662⟩ := by decide +kernel
theorem chunk073_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 73 12 12 = some ⟨-89730335732786237821528209362825848059,-42526067056546072032361386282482067700⟩ := by decide +kernel
theorem chunk073_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 73 24 12 = some ⟨-163846886191095037626912889450504382846,-91768338144643163943037451787833213550⟩ := by decide +kernel
theorem chunk073_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 73 36 12 = some ⟨-198403895666044536395773320965401864697,-120196149089096721852608548484603236972⟩ := by decide +kernel

theorem row073 : row 73 = some (R 73) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk073_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 73 24 12 12 chunk073_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 73 12 12 24 chunk073_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 73 0 12 36 chunk073_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
