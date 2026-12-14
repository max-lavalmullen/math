import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk066_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 66 0 12 = some ⟨-10438064968114477174362900569774775466,11766976684887054428254693456561288340⟩ := by decide +kernel
theorem chunk066_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 66 12 12 = some ⟨6146205763297179525647459169618291932,15456979607587637037099047383678916209⟩ := by decide +kernel

theorem row066 : row 66 = some (R 66) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk066_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 66 0 12 12 chunk066_00 h01
  exact h00
theorem chunk067_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 67 0 12 = some ⟨-13716936866995957120869488669352612952,8949676749674447577083122998477769839⟩ := by decide +kernel
theorem chunk067_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 67 12 12 = some ⟨5204916977093891889296612608364704392,14310647655313687023247622668225833868⟩ := by decide +kernel

theorem row067 : row 67 = some (R 67) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk067_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 67 0 12 12 chunk067_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
