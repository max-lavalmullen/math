import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk092_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 92 0 12 = some ⟨-116065405676592254468065288024822652389,-66841631942109843672589373564282608990⟩ := by decide +kernel
theorem chunk092_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 92 12 12 = some ⟨-33202450658389212165392114442333243597,-16938200958591959342160965871344392876⟩ := by decide +kernel

theorem row092 : row 92 = some (R 92) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk092_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 92 0 12 12 chunk092_00 h01
  exact h00
theorem chunk093_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 93 0 12 = some ⟨-120951157198568758567449050419124067405,-69741766929034959536533680659751501328⟩ := by decide +kernel
theorem chunk093_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 93 12 12 = some ⟨-35444439428831453553171234514105561155,-18262305955841705340226704068983484848⟩ := by decide +kernel

theorem row093 : row 93 = some (R 93) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk093_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 93 0 12 12 chunk093_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
