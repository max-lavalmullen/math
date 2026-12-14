import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk090_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 90 0 12 = some ⟨-121209436488857391584344999497008086142,-59792477721747085874471460679583428371⟩ := by decide +kernel
theorem chunk090_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 90 12 12 = some ⟨-41407236061028922451350092288929033295,-18896053240938723412786867982996557663⟩ := by decide +kernel

theorem row090 : row 90 = some (R 90) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk090_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 90 0 12 12 chunk090_00 h01
  exact h00
theorem chunk091_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 91 0 12 = some ⟨-124635701700569143362143798998554000384,-61710361891731735679352399201821427146⟩ := by decide +kernel
theorem chunk091_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 91 12 12 = some ⟨-43369416954703460294687686157474319372,-19959734893755614911607022108779667798⟩ := by decide +kernel

theorem row091 : row 91 = some (R 91) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk091_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 91 0 12 12 chunk091_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
