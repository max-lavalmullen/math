import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk080_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 80 0 12 = some ⟨-305547662495540534712897929180812157622,-232124701716100761454879613114483653819⟩ := by decide +kernel
theorem chunk080_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 80 12 12 = some ⟨-362715643793553281826036420967627177597,-287458705468915183440097888581698136679⟩ := by decide +kernel
theorem chunk080_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 80 24 12 = some ⟨-360723039145998927361407845536576864486,-292793421673092587805152924592353371534⟩ := by decide +kernel
theorem chunk080_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 80 36 12 = some ⟨-304292183345955257989676098803806905449,-252222581317254986848935593209360287950⟩ := by decide +kernel

theorem row080 : row 80 = some (R 80) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk080_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 80 24 12 12 chunk080_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 80 12 12 24 chunk080_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 80 0 12 36 chunk080_00 h01
  exact h00
theorem chunk081_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 81 0 12 = some ⟨-304376138082347724023970863138140993308,-231271402560329971757411015418827493669⟩ := by decide +kernel
theorem chunk081_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 81 12 12 = some ⟨-365830790095989727824898973675292669789,-288321500943011423841152777785695856688⟩ := by decide +kernel
theorem chunk081_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 81 24 12 = some ⟨-364800502880324698382227879166901425091,-296143054105764834841146093586380160721⟩ := by decide +kernel
theorem chunk081_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 81 36 12 = some ⟨-308988686598098620748871133393792178008,-255932207508890945277758406252802139490⟩ := by decide +kernel

theorem row081 : row 81 = some (R 81) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk081_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 81 24 12 12 chunk081_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 81 12 12 24 chunk081_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 81 0 12 36 chunk081_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
