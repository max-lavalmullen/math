import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 8 0 12 = some ⟨448720034478698384289498172314679127,1511606962741093414234735494785056646⟩ := by decide +kernel
theorem chunk008_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 8 12 12 = some ⟨2456826698840014945385908593595186108,6847814847537317875164396009902952007⟩ := by decide +kernel
theorem chunk008_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 8 24 12 = some ⟨2975178808137122191548236269935193638,9470912378152928850785460587552397119⟩ := by decide +kernel
theorem chunk008_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 8 36 12 = some ⟨1804206457678701171211088957071569181,6976180241095669589946550184594528744⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk008_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 8 24 12 12 chunk008_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 8 12 12 24 chunk008_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 8 0 12 36 chunk008_00 h01
  exact h00
theorem chunk009_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 9 0 12 = some ⟨486221844670070001494653572378458025,1940550427238658264585283506224877603⟩ := by decide +kernel
theorem chunk009_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 9 12 12 = some ⟨2681540175324757749539662307411257005,8410674586961277943946912423244939229⟩ := by decide +kernel
theorem chunk009_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 9 24 12 = some ⟨2916857893930502036803951129724085233,11048609099712997473856162565923316952⟩ := by decide +kernel
theorem chunk009_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 9 36 12 = some ⟨1559965949192765875672985058294660401,7665470914779853867059317578199541418⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk009_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 9 24 12 12 chunk009_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 9 12 12 24 chunk009_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 9 0 12 36 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
