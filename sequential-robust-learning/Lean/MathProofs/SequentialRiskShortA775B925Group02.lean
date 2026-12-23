import MathProofs.SequentialRiskShortA775B925Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA775B925
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 4 0 8 = some ⟨0,5927677833971055560813542467638832091⟩ := by decide +kernel
theorem chunk004_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 4 8 8 = some ⟨0,4040908340464374664734385615027957800⟩ := by decide +kernel
theorem chunk004_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 4 16 8 = some ⟨0,211069009532006949442683980243571694⟩ := by decide +kernel
theorem chunk004_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 4 24 8 = some ⟨0,1098850824938911933188372641548990⟩ := by decide +kernel
theorem chunk004_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 4 32 8 = some ⟨0,633314163104142620982537417962⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk004_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 4 24 8 8 chunk004_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 4 16 8 16 chunk004_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 4 8 8 24 chunk004_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 4 0 8 32 chunk004_00 h01
  exact h00
theorem chunk005_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 5 0 8 = some ⟨0,6830046598166399599903380051640509716⟩ := by decide +kernel
theorem chunk005_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 5 8 8 = some ⟨0,4253651477009113162347219705246005913⟩ := by decide +kernel
theorem chunk005_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 5 16 8 = some ⟨0,190541603090025803652001662009718891⟩ := by decide +kernel
theorem chunk005_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 5 24 8 = some ⟨0,758602166321180605740757775839648⟩ := by decide +kernel
theorem chunk005_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 5 32 8 = some ⟨0,337638323360124167782470772833⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk005_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 5 24 8 8 chunk005_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 5 16 8 16 chunk005_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 5 8 8 24 chunk005_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 5 0 8 32 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA775B925
