import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk096_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 96 0 12 = some ⟨-141796572066688546841210150685818764912,-69965886844881619122095447981615455041⟩ := by decide +kernel
theorem chunk096_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 96 12 12 = some ⟨-53494030008844051899659615541285960563,-25110192877405149859820866158771613421⟩ := by decide +kernel

theorem row096 : row 96 = some (R 96) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk096_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 96 0 12 12 chunk096_00 h01
  exact h00
theorem chunk097_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 97 0 12 = some ⟨-145197796607659561440618820720641807020,-71539234373447147812847696273864967354⟩ := by decide +kernel
theorem chunk097_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 97 12 12 = some ⟨-55667746616344512154354685481363916127,-26187775619237198594943298145902799642⟩ := by decide +kernel

theorem row097 : row 97 = some (R 97) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk097_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 97 0 12 12 chunk097_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
