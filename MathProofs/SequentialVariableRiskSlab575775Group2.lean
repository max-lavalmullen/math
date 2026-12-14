import MathProofs.SequentialVariableRiskSlab575775Values
open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.VariableRiskSlab575775
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk08_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 0 16 = some ⟨0,42593391457728755200090512572110650987⟩ := by decide +kernel
theorem chunk08_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 16 16 = some ⟨146144088986671749944491,17112781027525428534248943100488704⟩ := by decide +kernel

theorem row08 : row 8 = some (R 8) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 0 16 16 chunk08_0 chunk08_1
theorem chunk09_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 0 16 = some ⟨0,66281350343642457580048715402318642570⟩ := by decide +kernel
theorem chunk09_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 16 16 = some ⟨17160637003418354869589,11904498319989027730494616333521933⟩ := by decide +kernel

theorem row09 : row 9 = some (R 9) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 0 16 16 chunk09_0 chunk09_1
theorem chunk10_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 0 16 = some ⟨0,97000875789393332776417239255673540483⟩ := by decide +kernel
theorem chunk10_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 16 16 = some ⟨1733830350440941144753,7861680146835894990976817357442356⟩ := by decide +kernel

theorem row10 : row 10 = some (R 10) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 10 0 16 16 chunk10_0 chunk10_1
theorem chunk11_0 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 0 16 = some ⟨265303667975335013766827584122599972,140592719007441702207288345612165192986⟩ := by decide +kernel
theorem chunk11_1 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 16 16 = some ⟨99492855925905376410,5216068075686766582209597966435222⟩ := by decide +kernel

theorem row11 : row 11 = some (R 11) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  exact variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 11 0 16 16 chunk11_0 chunk11_1
#print axioms row08

end MathProofs.SequentialRobustLearning.VariableRiskSlab575775
