import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk062_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 62 0 12 = some ⟨-13293945607480594144415340630946649319,-3046519978730022386062072411689015278⟩ := by decide +kernel
theorem chunk062_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 62 12 12 = some ⟨-64531211746594206460248276726032274744,-25766903927440520486231270711974450757⟩ := by decide +kernel
theorem chunk062_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 62 24 12 = some ⟨-116225664392667288730890467140951531766,-57867636200272437469081612171283181053⟩ := by decide +kernel
theorem chunk062_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 62 36 12 = some ⟨-132480309609508069347280843125877692717,-73708303107315676941468570154931990288⟩ := by decide +kernel

theorem row062 : row 62 = some (R 62) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk062_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 62 24 12 12 chunk062_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 62 12 12 24 chunk062_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 62 0 12 36 chunk062_00 h01
  exact h00
theorem chunk063_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 63 0 12 = some ⟨-13927816068835566213720162609284325027,-3417227671814570111743917517546617999⟩ := by decide +kernel
theorem chunk063_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 63 12 12 = some ⟨-67606398426153112246714315987451985569,-27949222808132660137703479146791355213⟩ := by decide +kernel
theorem chunk063_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 63 24 12 = some ⟨-122033359572560257808889229496535089371,-62109296424675946748815453299803707946⟩ := by decide +kernel
theorem chunk063_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 63 36 12 = some ⟨-139615623949895688608946660331129359944,-79045534380091930185743095652039159637⟩ := by decide +kernel

theorem row063 : row 63 = some (R 63) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk063_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 63 24 12 12 chunk063_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 63 12 12 24 chunk063_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 63 0 12 36 chunk063_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
