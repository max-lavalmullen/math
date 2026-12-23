import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 4 0 12 = some ⟨205669432455010228888587453156188564,717998890612912840520814596866092613⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 4 12 12 = some ⟨1133542725134242119905217687418613948,3584034375010632897120414140109059719⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 4 24 12 = some ⟨1602694821434987513020918100299489516,5598621199843321754375191429594063700⟩ := by decide +kernel
theorem chunk004_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 4 36 12 = some ⟨1182220669292794042363786343772554281,4803845123048470401155488179138099848⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk004_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 4 24 12 12 chunk004_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 4 12 12 24 chunk004_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 4 0 12 36 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 5 0 12 = some ⟨336776876268095946054398902529733665,1171596726609308911716466201337025802⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 5 12 12 = some ⟨1833855830465381647259795484344979013,5663643179441547193081549458352132107⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 5 24 12 = some ⟨2419393847123375910251202263170422705,8460185659592778532673740231119634731⟩ := by decide +kernel
theorem chunk005_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 5 36 12 = some ⟨1629276727347159796191201208851084287,6836253047971067135814375834182412278⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk005_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 5 24 12 12 chunk005_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 5 12 12 24 chunk005_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 5 0 12 36 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
