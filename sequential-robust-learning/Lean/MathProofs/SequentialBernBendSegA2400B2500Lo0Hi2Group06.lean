import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 12 0 12 = some ⟨-23191170850490630714318514533098003,3240485504826958594989207431744398406⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 12 12 12 = some ⟨524907614492844621520561143860259824,11698008410907316312742842805201654856⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 12 24 12 = some ⟨-1633094604138241741007416361691008262,12523983041337463254716875066954489222⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 12 36 12 = some ⟨-1963332600206197879703114579827320804,7136416048134183277250078128717145650⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk012_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 12 24 12 12 chunk012_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 12 12 12 24 chunk012_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 12 0 12 36 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 13 0 12 = some ⟨-632882964825486747536505244638682572,3585767663564378671099943318027678314⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 13 12 12 = some ⟨-2203080133736383879100447917992682257,11917063490447198455343971961063652932⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 13 24 12 = some ⟨-5766497647221651195171010266962407041,11533259246014676852135095474082778795⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 13 36 12 = some ⟨-4307627312955925827694069220177587422,6106323268383407270949555917431591228⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk013_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 13 24 12 12 chunk013_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 13 12 12 24 chunk013_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 13 0 12 36 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
