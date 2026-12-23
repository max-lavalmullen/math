import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 20 0 12 = some ⟨-15337813539056658575037083713868891502,1697499076207686815726533538022866955⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 20 12 12 = some ⟨-57033237627668434128660844551362170616,-6820299848019827721948314329708118705⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 20 24 12 = some ⟨-56963069329658897287120644769760133270,-13042550429626993909641067023164366913⟩ := by decide +kernel
theorem chunk020_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 20 36 12 = some ⟨-24905148063379520595846594341293709077,-5589171126115219526119048555538668170⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk020_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 20 24 12 12 chunk020_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 20 12 12 24 chunk020_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 20 0 12 36 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 21 0 12 = some ⟨-19236630147913197437874203255212390112,687474151224020372142025701023085384⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 21 12 12 = some ⟨-69687118571358433752447800196398949388,-11674522750025512248498178796256467393⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 21 24 12 = some ⟨-65978590012645257694739183187964544556,-18046444604927942666995822945789082637⟩ := by decide +kernel
theorem chunk021_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 21 36 12 = some ⟨-27792114365004748313411145101388804473,-7365978975606630297253221444847884247⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk021_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 21 24 12 12 chunk021_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 21 12 12 24 chunk021_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 21 0 12 36 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
