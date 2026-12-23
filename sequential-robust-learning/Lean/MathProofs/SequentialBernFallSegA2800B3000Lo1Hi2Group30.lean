import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk060_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 60 0 12 = some ⟨-11830670570165415926893892654032705267,13905218374861277736472681882975190460⟩ := by decide +kernel
theorem chunk060_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 60 12 12 = some ⟨4583772734572133633958469119285914275,15842446434863943578650218056324521102⟩ := by decide +kernel

theorem row060 : row 60 = some (R 60) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk060_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 60 0 12 12 chunk060_00 h01
  exact h00
theorem chunk061_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 61 0 12 = some ⟨-14887499986265965731924251540054551512,11173873307773410496725040787056839566⟩ := by decide +kernel
theorem chunk061_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 61 12 12 = some ⟨3634666021708084650624431075694247404,14681330034811361381709235683902436514⟩ := by decide +kernel

theorem row061 : row 61 = some (R 61) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk061_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 61 0 12 12 chunk061_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
