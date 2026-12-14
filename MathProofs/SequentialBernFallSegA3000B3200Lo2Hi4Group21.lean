import MathProofs.SequentialBernFallSegA3000B3200Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk042_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 42 0 12 = some ⟨-7972605480348285467656328617991410499,-1527867587416360392776431783257970308⟩ := by decide +kernel
theorem chunk042_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 42 12 12 = some ⟨40747565588803129579069936089663290,238182566767361863124276162394827098⟩ := by decide +kernel

theorem row042 : row 42 = some (R 42) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk042_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 42 0 12 12 chunk042_00 h01
  exact h00
theorem chunk043_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 43 0 12 = some ⟨-8888899651388359926772460970766195837,-1871002399688317110055710394765974465⟩ := by decide +kernel
theorem chunk043_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 43 12 12 = some ⟨30453202817141196752342905747929760,206788857996514111804895985302306826⟩ := by decide +kernel

theorem row043 : row 43 = some (R 43) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk043_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 43 0 12 12 chunk043_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
