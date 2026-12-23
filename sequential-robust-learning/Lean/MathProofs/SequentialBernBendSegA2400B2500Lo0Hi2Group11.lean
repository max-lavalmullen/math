import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 22 0 12 = some ⟨-23346553714839502397581247110296000132,-445024228199689353819515455351169285⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 22 12 12 = some ⟨-82930846077866618970480806884271703486,-16982955261362315067973515151019583575⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 22 24 12 = some ⟨-74743275874211476996598967285257294460,-23323158045221548228443117028594060742⟩ := by decide +kernel
theorem chunk022_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 22 36 12 = some ⟨-30522790285909886021984836789436366873,-9189904283707213384203043664172591653⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk022_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 22 24 12 12 chunk022_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 22 12 12 24 chunk022_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 22 0 12 36 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 23 0 12 = some ⟨-27723830001186506760041067329397293879,-1642435262168031572423374546578843967⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 23 12 12 = some ⟨-96597399393134570336920138625335504904,-22672294760877771990671548576049920073⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 23 24 12 = some ⟨-83520726878048092957805402558706762839,-28626039118267819613067996601939158117⟩ := by decide +kernel
theorem chunk023_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 23 36 12 = some ⟨-33209603320081324700041145036352243497,-11000186383967130525378820158747827146⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk023_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 23 24 12 12 chunk023_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 23 12 12 24 chunk023_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 23 0 12 36 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
