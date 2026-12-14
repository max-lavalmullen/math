import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk074_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 74 0 12 = some ⟨-18424552760250578031291112781037670924,-5965709617047129672461796571220674327⟩ := by decide +kernel
theorem chunk074_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 74 12 12 = some ⟨-90699763663087900723951084015879362014,-43115155690950874446764316872569274581⟩ := by decide +kernel
theorem chunk074_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 74 24 12 = some ⟨-166080963346775860630852603244476944220,-93131721405756999489195006253100327482⟩ := by decide +kernel
theorem chunk074_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 74 36 12 = some ⟨-202787495370753455364983831634559151241,-122629027385170288190094183858527122913⟩ := by decide +kernel

theorem row074 : row 74 = some (R 74) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk074_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 74 24 12 12 chunk074_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 74 12 12 24 chunk074_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 74 0 12 36 chunk074_00 h01
  exact h00
theorem chunk075_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 75 0 12 = some ⟨-18474664183813535285056189544344390162,-5969504869727595006147193663182688701⟩ := by decide +kernel
theorem chunk075_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 75 12 12 = some ⟨-91248194273581572389571339282016847287,-43473750986202721326636239531915142284⟩ := by decide +kernel
theorem chunk075_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 75 24 12 = some ⟨-167820659465312092784045901124276288177,-94122586749516713912662067490604615524⟩ := by decide +kernel
theorem chunk075_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 75 36 12 = some ⟨-206401716395678514273723936437180969518,-124834183035366622972665850557916986518⟩ := by decide +kernel

theorem row075 : row 75 = some (R 75) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk075_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 75 24 12 12 chunk075_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 75 12 12 24 chunk075_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 75 0 12 36 chunk075_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
