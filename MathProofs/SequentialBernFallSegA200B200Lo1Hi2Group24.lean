import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk048_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 48 0 12 = some ⟨-160669482193623979277439117846627206357,-129965514584055466113725417672609302355⟩ := by decide +kernel
theorem chunk048_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 48 12 12 = some ⟨-170105202423020283520409022647927429791,-139194167140205860421026158106145164231⟩ := by decide +kernel
theorem chunk048_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 48 24 12 = some ⟨-157075742579305117338451238017362170423,-129555629798397301490933270162183854255⟩ := by decide +kernel
theorem chunk048_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 48 36 12 = some ⟨-128932758587234866630936033328406969871,-106635720738694212975233434235697669762⟩ := by decide +kernel

theorem row048 : row 48 = some (R 48) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk048_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 48 24 12 12 chunk048_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 48 12 12 24 chunk048_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 48 0 12 36 chunk048_00 h01
  exact h00
theorem chunk049_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 49 0 12 = some ⟨-166943856286413216074202125724860856703,-135589457245899530774180714220521256095⟩ := by decide +kernel
theorem chunk049_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 49 12 12 = some ⟨-177164481366219566577809667486144390051,-145455370491047892882265565811686479386⟩ := by decide +kernel
theorem chunk049_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 49 24 12 = some ⟨-163561852055715479698867902402818669190,-135328039052668496478177113665882182356⟩ := by decide +kernel
theorem chunk049_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 49 36 12 = some ⟨-134388986353241020675111388544835107237,-111363673300282772097134962022320359659⟩ := by decide +kernel

theorem row049 : row 49 = some (R 49) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk049_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 49 24 12 12 chunk049_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 49 12 12 24 chunk049_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 49 0 12 36 chunk049_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
