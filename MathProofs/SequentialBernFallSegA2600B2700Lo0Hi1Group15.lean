import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 30 0 12 = some ⟨1766645832723689599661333187450243417,3446646677592763522442875495431402303⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 30 12 12 = some ⟨11715205286983745505047442529250619333,19304981673986251091862491718953094687⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 30 24 12 = some ⟨24169560687924343953846083438819774081,39171635453158995674850659873041893914⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 30 36 12 = some ⟨31666295721042659601811548683716689183,51655856206287845660883387241300926361⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk030_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 30 24 12 12 chunk030_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 30 12 12 24 chunk030_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 30 0 12 36 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 31 0 12 = some ⟨1830341815611715127249150470434344431,3534400939835369354204507277524666583⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 31 12 12 = some ⟨11993287551046730949399354653586543464,19731639135746042054818416660650141247⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 31 24 12 = some ⟨24381011056867758905411810752225168442,39760466010928856470385327648262026604⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 31 36 12 = some ⟨31557576054720962998393355550993354923,51973170887397791391841804058576275010⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk031_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 31 24 12 12 chunk031_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 31 12 12 24 chunk031_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 31 0 12 36 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
