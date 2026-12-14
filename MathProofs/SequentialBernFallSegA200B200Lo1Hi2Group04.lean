import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 8 0 12 = some ⟨-1676046095741820688740006182943635212,-952020593285902211149545580371654549⟩ := by decide +kernel
theorem chunk008_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 8 12 12 = some ⟨-1809875553034521552033960624414291256,-1031098163466735452975267290137901291⟩ := by decide +kernel
theorem chunk008_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 8 24 12 = some ⟨-1728352571343883347782700586377322248,-999733744605039411593326906454320052⟩ := by decide +kernel
theorem chunk008_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 8 36 12 = some ⟨-1485373613372056877436435701723979950,-864477479248407638972268409643331829⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk008_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 8 24 12 12 chunk008_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 8 12 12 24 chunk008_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 8 0 12 36 chunk008_00 h01
  exact h00
theorem chunk009_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 9 0 12 = some ⟨-2285800362619768022534535205009625413,-1357976154149824143089446144564556171⟩ := by decide +kernel
theorem chunk009_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 9 12 12 = some ⟨-2470551002000217885131720354884022955,-1487693767611483799393700911817557083⟩ := by decide +kernel
theorem chunk009_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 9 24 12 = some ⟨-2350363920525971288872299495135186501,-1427115888312439699459033072449303895⟩ := by decide +kernel
theorem chunk009_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 9 36 12 = some ⟨-2014118253094480555463722572060713106,-1229974237715671958811131708792112479⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk009_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 9 24 12 12 chunk009_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 9 12 12 24 chunk009_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 9 0 12 36 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
