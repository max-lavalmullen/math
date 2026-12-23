import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk068_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 68 0 12 = some ⟨-17093074674390581892555227749367599976,6076336286234519702765598650050872970⟩ := by decide +kernel
theorem chunk068_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 68 12 12 = some ⟨4209383087250914897883232403694115375,13164853886543942302143737517652393315⟩ := by decide +kernel

theorem row068 : row 68 = some (R 68) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk068_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 68 0 12 12 chunk068_00 h01
  exact h00
theorem chunk069_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 69 0 12 = some ⟨-20602926812541350824219367470309026671,3124545373685815623648413177642195068⟩ := by decide +kernel
theorem chunk069_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 69 12 12 = some ⟨3154644483200855802965488061922889523,12001303001483701853066295635266491558⟩ := by decide +kernel

theorem row069 : row 69 = some (R 69) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk069_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 69 0 12 12 chunk069_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
