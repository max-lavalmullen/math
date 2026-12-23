import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk082_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 82 0 12 = some ⟨-90773436229973184149570988843508870119,-42510262508875601824886922662880519795⟩ := by decide +kernel
theorem chunk082_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 82 12 12 = some ⟨-26263429502486832133474366183913684443,-10077659908224229679190872409192729484⟩ := by decide +kernel

theorem row082 : row 82 = some (R 82) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk082_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 82 0 12 12 chunk082_00 h01
  exact h00
theorem chunk083_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 83 0 12 = some ⟨-94853372316260699188833618210557218129,-44864976598047659287789790429617557111⟩ := by decide +kernel
theorem chunk083_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 83 12 12 = some ⟨-28130717658833968957279324630312463484,-11170933761122986358025462706454820061⟩ := by decide +kernel

theorem row083 : row 83 = some (R 83) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk083_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 83 0 12 12 chunk083_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
