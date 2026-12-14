import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 26 0 12 = some ⟨2302881141877102312343489963732013823,5035555303695862701928975560305598543⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 26 12 12 = some ⟨13739534988247015736667021563810887180,25863367981845971178254174062854329682⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 26 24 12 = some ⟨23876255827799712557009450894278444856,44962771641082384422664497761399528637⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk026_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 26 12 12 12 chunk026_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 26 0 12 24 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 27 0 12 = some ⟨2400119707837316361280178401831928086,5218924859489919512783994454397543966⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 27 12 12 = some ⟨14080880001606841592878102580043208015,26716971778441941776090832459104572888⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 27 24 12 = some ⟨24005442246660335272553884806027785324,45935104767588918318744089435825223035⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk027_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 27 12 12 12 chunk027_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 27 0 12 24 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
