import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 10 0 12 = some ⟨446540973333869174715261183191892507,2389642878543885337002067230625207047⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 10 12 12 = some ⟨2539057012542578041566833017158939242,9829072286797559605920705885855240207⟩ := by decide +kernel
theorem chunk010_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 10 24 12 = some ⟨2296082851575448748551436457151611391,12176435167573420116106289203837235926⟩ := by decide +kernel
theorem chunk010_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 10 36 12 = some ⟨959689268484359919841497059090955675,7938132265059483249295803769982728624⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk010_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 10 24 12 12 chunk010_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 10 12 12 24 chunk010_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 10 0 12 36 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 11 0 12 = some ⟨308799241003609186513124124911810685,2827255442501109929028012653774149700⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 11 12 12 = some ⟨1899801964223011507640862094743337716,10950775651401543982164284348732621368⟩ := by decide +kernel
theorem chunk011_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 11 24 12 = some ⟨1002935302010928742835671819536535132,12696955528607025133578998558284564880⟩ := by decide +kernel
theorem chunk011_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 11 36 12 = some ⟨1322626126148525779321766618058296,7743197194134601807429701194150947607⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk011_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 11 24 12 12 chunk011_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 11 12 12 24 chunk011_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 11 0 12 36 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
