import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 12 0 12 = some ⟨199702634663471927800807955673900443,563791239022555569896733979852656955⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 12 12 12 = some ⟨1599929360936257100435396383164578020,3185707962217635239715571700999206378⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 12 24 12 = some ⟨3863399608343195919476904363470147678,7235882673795309355957535549898718018⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 12 36 12 = some ⟨5999262355260896720622759594103752154,11197244595944250408807884627214383259⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk012_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 12 24 12 12 chunk012_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 12 12 12 24 chunk012_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 12 0 12 36 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 13 0 12 = some ⟨260807494547748011999067152471405997,680863122178329857095256920149523286⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 13 12 12 = some ⟨2008536376700702530648989582283188242,3846442997427215418747876917615972938⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 13 24 12 = some ⟨4803585001600810847584713123067186243,8769546304175532131596476913480730201⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 13 36 12 = some ⟨7402695407070623728123663453897289787,13474100101123263169152697544808972112⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk013_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 13 24 12 12 chunk013_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 13 12 12 24 chunk013_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 13 0 12 36 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
