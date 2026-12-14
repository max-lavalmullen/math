import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 12 0 12 = some ⟨1366538156569749227474482858329119293,3245936320200150334297215338887182282⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 12 12 12 = some ⟨7501002243033716477516726913870315898,14946515831809435905060284151424980766⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 12 24 12 = some ⟨10372453141149582656006592504768879630,21594449414186959248570897503800635010⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 12 36 12 = some ⟨7627757093309747891410620489200524250,16988270217418852569911712940542082127⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk012_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 12 24 12 12 chunk012_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 12 12 12 24 chunk012_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 12 0 12 36 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 13 0 12 = some ⟨1656195763396727231623370940318734627,3865340069905971231728567240814451312⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 13 12 12 = some ⟨8959226370532772212943339799473272081,17489015880328118952347670789965065699⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 13 24 12 = some ⟨12110655783625238789266417165752455030,24720119228098430688138053937090337564⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 13 36 12 = some ⟨8744319055458936477997847781781327942,19014243690389407683615848481204770392⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk013_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 13 24 12 12 chunk013_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 13 12 12 24 chunk013_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 13 0 12 36 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
