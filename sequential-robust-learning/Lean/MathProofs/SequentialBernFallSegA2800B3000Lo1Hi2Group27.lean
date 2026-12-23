import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk054_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 54 0 12 = some ⟨4555063801696778586187886833276238310,28699214338293164283401286687142935581⟩ := by decide +kernel
theorem chunk054_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 54 12 12 = some ⟨9375854680745635197078755910985105137,22142475329718333572299696467491520861⟩ := by decide +kernel

theorem row054 : row 54 = some (R 54) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk054_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 54 0 12 12 chunk054_00 h01
  exact h00
theorem chunk055_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 55 0 12 = some ⟨2152022933742657375790421269156908584,26374806367478684305884330951587509946⟩ := by decide +kernel
theorem chunk055_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 55 12 12 = some ⟨8643208641322802988859521818609604388,21125156828617688305258400339135194706⟩ := by decide +kernel

theorem row055 : row 55 = some (R 55) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk055_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 55 0 12 12 chunk055_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
