import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 16 0 12 = some ⟨6714810404213149828166415526160335299,13706698988360862537113664616939433738⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 16 12 12 = some ⟨5256224503530318124166479015232346291,11385044763994313371220444211455405800⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk016_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 16 0 12 12 chunk016_00 h01
  exact h00
theorem chunk017_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 17 0 12 = some ⟨7757302271517777628904497050229828530,15659720192846229461651936687782640916⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 17 12 12 = some ⟨5977512813446205894770157583337806253,12831498324611251615652370414611255425⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk017_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 17 0 12 12 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
