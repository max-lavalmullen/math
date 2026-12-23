import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk042_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 42 0 12 = some ⟨29346991574245633246577540708419680017,51404887032117773528177067109399600857⟩ := by decide +kernel
theorem chunk042_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 42 12 12 = some ⟨18172693942442332929915814889080066314,32074409530098610850516938208061825135⟩ := by decide +kernel

theorem row042 : row 42 = some (R 42) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk042_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 42 0 12 12 chunk042_00 h01
  exact h00
theorem chunk043_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 43 0 12 = some ⟨29136814978518531391871481606301855639,51291194850994972492294087510172888936⟩ := by decide +kernel
theorem chunk043_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 43 12 12 = some ⟨18176315593366061671030375339475066274,31900273591385311365174658005408316571⟩ := by decide +kernel

theorem row043 : row 43 = some (R 43) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk043_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 43 0 12 12 chunk043_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
