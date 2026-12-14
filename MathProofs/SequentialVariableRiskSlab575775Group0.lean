import MathProofs.SequentialVariableRiskSlab575775Values
open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.VariableRiskSlab575775
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk00_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 0 16 = some ⟨0,812059657452207106557354641683454569⟩ := by decide +kernel
theorem chunk00_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 16 16 = some ⟨0,6255152820442886565376394951269505⟩ := by decide +kernel

theorem row00 : row 0 = some (R 0) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 0 0 16 16 chunk00_0 chunk00_1
theorem chunk01_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 0 16 = some ⟨0,3804311844509534437739890527994908263⟩ := by decide +kernel
theorem chunk01_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 16 16 = some ⟨0,22534651667677035748820489044952654⟩ := by decide +kernel

theorem row01 : row 1 = some (R 1) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 1 0 16 16 chunk01_0 chunk01_1
theorem chunk02_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 0 16 = some ⟨0,8834632066710199755427116967027713670⟩ := by decide +kernel
theorem chunk02_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 16 16 = some ⟨0,38601712128083254966647460308057835⟩ := by decide +kernel

theorem row02 : row 2 = some (R 2) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 0 16 16 chunk02_0 chunk02_1
theorem chunk03_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 0 16 = some ⟨0,14254559885052721377787044835700496041⟩ := by decide +kernel
theorem chunk03_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 16 16 = some ⟨0,45108945849482944508150144199454330⟩ := by decide +kernel

theorem row03 : row 3 = some (R 3) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 0 16 16 chunk03_0 chunk03_1
#print axioms row00

end MathProofs.SequentialRobustLearning.VariableRiskSlab575775
