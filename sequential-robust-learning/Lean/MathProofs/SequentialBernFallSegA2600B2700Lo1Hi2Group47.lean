import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk094_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 94 0 12 = some ⟨-125226873308192520735810823911819503708,-72680073801615976237848739948067219967⟩ := by decide +kernel
theorem chunk094_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 94 12 12 = some ⟨-37494017437935884317144284853054509603,-19599014110445718885619964000936133805⟩ := by decide +kernel

theorem row094 : row 94 = some (R 94) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk094_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 94 0 12 12 chunk094_00 h01
  exact h00
theorem chunk095_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 95 0 12 = some ⟨-129791944470355415406810574717762132695,-75857251630358038191027597526086733366⟩ := by decide +kernel
theorem chunk095_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 95 12 12 = some ⟨-39670747827564385896852497683651442294,-21025044582849526652089136109893614479⟩ := by decide +kernel

theorem row095 : row 95 = some (R 95) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk095_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 95 0 12 12 chunk095_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
