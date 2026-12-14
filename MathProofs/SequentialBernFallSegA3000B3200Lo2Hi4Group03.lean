import MathProofs.SequentialBernFallSegA3000B3200Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 6 0 12 = some ⟨1070337269415287526519754855947982381,5268420561600742594325866714726315213⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 6 12 12 = some ⟨85667901520512881360834587193562824,504007364970992950057179792343774190⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk006_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 6 0 12 12 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 7 0 12 = some ⟨1447737442510639959042666901372661453,6574132108516695583341597499417440526⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 7 12 12 = some ⟨113820610543086986495161144327506568,594594651840441540145020245406945939⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk007_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 7 0 12 12 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
