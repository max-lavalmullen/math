import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 26 0 12 = some ⟨-82186011707796993536025919099373536217,-8157536516278227486654664928324911985⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 26 12 12 = some ⟨-237877531697842267514105737212788555846,-53034758768109285371629865725603243612⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 26 24 12 = some ⟨-175378744831551059051135204921443614900,-63617950749042048691136018104398134233⟩ := by decide +kernel
theorem chunk026_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 26 36 12 = some ⟨-65885361909455842010111660029241830752,-30798038494773058662783162882469191702⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk026_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 26 24 12 12 chunk026_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 26 12 12 24 chunk026_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 26 0 12 36 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 27 0 12 = some ⟨-82743882596396544155139203691108821398,-3723851377234904326011123659428600545⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 27 12 12 = some ⟨-235437190990408102076218733156892035930,-45507006600988239290310179780445124540⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 27 24 12 = some ⟨-176774378650958224113687406776168712334,-61878767168986624069050085502882003386⟩ := by decide +kernel
theorem chunk027_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 27 36 12 = some ⟨-69183218279043449256337349372420623948,-32549883453543456794452890511059661989⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk027_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 27 24 12 12 chunk027_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 27 12 12 24 chunk027_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 27 0 12 36 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
