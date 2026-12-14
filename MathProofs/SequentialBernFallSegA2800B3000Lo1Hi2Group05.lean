import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 10 0 12 = some ⟨1946053439165441727121350134520399698,4500509470580114861356516648270027401⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 10 12 12 = some ⟨1667710522131345373971220218451186616,4024538878391637541953389332129502116⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk010_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 10 0 12 12 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 11 0 12 = some ⟨2549374146769475277393304476410199537,5679579016785431532515604464984392720⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 11 12 12 = some ⟨2153746663968971237923397353759308318,5023900024962369601823861398978069051⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk011_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 11 0 12 12 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
