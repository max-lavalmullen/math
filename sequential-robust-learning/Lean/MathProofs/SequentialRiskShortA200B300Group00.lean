import MathProofs.SequentialRiskShortA200B300Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA200B300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 0 8 = some ⟨0,140696541826352031273953611145632917⟩ := by decide +kernel
theorem chunk000_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 8 8 = some ⟨0,246977684527441674391447112754088204⟩ := by decide +kernel
theorem chunk000_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 16 8 = some ⟨0,59247110859573422497720385611043541⟩ := by decide +kernel
theorem chunk000_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 24 8 = some ⟨0,3021946587991429485054380065763701⟩ := by decide +kernel
theorem chunk000_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 32 8 = some ⟨0,34951024935469429989245837314836⟩ := by decide +kernel
theorem chunk000_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 40 8 = some ⟨0,99597547822809479530684244312⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk000_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 32 8 8 chunk000_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 24 8 16 chunk000_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 16 8 24 chunk000_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 8 8 32 chunk000_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 0 0 8 40 chunk000_00 h01
  exact h00
theorem chunk001_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 0 8 = some ⟨1711183619723370002631076485451618,1034476252290636421352953982480533606⟩ := by decide +kernel
theorem chunk001_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 8 8 = some ⟨8373443319094692499977606192936029,1692961790468567830708626990282977215⟩ := by decide +kernel
theorem chunk001_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 16 8 = some ⟨2908200654731303365040512832381658,392988692298147882488737218467064634⟩ := by decide +kernel
theorem chunk001_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 24 8 = some ⟨142524380524781254534088438596241,18538406777670148523426706144977224⟩ := by decide +kernel
theorem chunk001_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 32 8 = some ⟨1606356379662499527725003656093,202843286471326766381572284231657⟩ := by decide +kernel
theorem chunk001_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 40 8 = some ⟨3602992245877248299953122414,521866647251885681783900919494⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk001_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 32 8 8 chunk001_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 24 8 16 chunk001_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 16 8 24 chunk001_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 8 8 32 chunk001_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 1 0 8 40 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA200B300
