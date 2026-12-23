import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 32 0 12 = some ⟨2173566147856017272214152860160691347,5528141004031004499823076850258326136⟩ := by decide +kernel
theorem chunk032_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 32 12 12 = some ⟨12720144325272671961990224351279910136,27483326209135628984147694316857883710⟩ := by decide +kernel
theorem chunk032_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 32 24 12 = some ⟨20131072170164297790547383711644997306,45037044988845288354824271803600899078⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk032_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 32 12 12 12 chunk032_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 32 0 12 24 chunk032_00 h01
  exact h00
theorem chunk033_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 33 0 12 = some ⟨1899397846435271564581818698804739063,5506896589434247770808032011334878463⟩ := by decide +kernel
theorem chunk033_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 33 12 12 = some ⟨11355476906647817305866275550610152381,26894123769913396816759458366303458467⟩ := by decide +kernel
theorem chunk033_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 33 24 12 = some ⟨18031226968304915061706963566485145047,43481223534696994642784067757215580852⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk033_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 33 12 12 12 chunk033_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 33 0 12 24 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
