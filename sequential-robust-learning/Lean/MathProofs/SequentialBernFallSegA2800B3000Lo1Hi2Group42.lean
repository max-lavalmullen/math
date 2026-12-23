import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk084_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 84 0 12 = some ⟨-98477514883618925340082993755653641360,-47038186252919010660016193171624447255⟩ := by decide +kernel
theorem chunk084_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 84 12 12 = some ⟨-29910433952533537375519896441466904072,-12240179643954206105440802966984518176⟩ := by decide +kernel

theorem row084 : row 84 = some (R 84) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk084_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 84 0 12 12 chunk084_00 h01
  exact h00
theorem chunk085_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 85 0 12 = some ⟨-102536754038156819909455678591631288501,-49373469909558649099101977378523950073⟩ := by decide +kernel
theorem chunk085_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 85 12 12 = some ⟨-31838100710924754030566171070679705968,-13394998151788168626340138354977993175⟩ := by decide +kernel

theorem row085 : row 85 = some (R 85) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk085_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 85 0 12 12 chunk085_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
