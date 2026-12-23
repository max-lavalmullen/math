import MathProofs.SequentialRiskShortA300B450Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA300B450
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 0 8 = some ⟨142285424526487310440501108054645639,25892790251882047526395291321685843878⟩ := by decide +kernel
theorem chunk004_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 8 8 = some ⟨200133984642957826658374157565928846,10831558083396573133955211944882106647⟩ := by decide +kernel
theorem chunk004_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 16 8 = some ⟨2256170109188838399493011608675907,108378114518184483504363611059758771⟩ := by decide +kernel
theorem chunk004_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 24 8 = some ⟨475103883401075353093327570960,38562726728190457518110059229188⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk004_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 16 8 8 chunk004_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 8 8 16 chunk004_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 4 0 8 24 chunk004_00 h01
  exact h00
theorem chunk005_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 0 8 = some ⟨135070371567448669334159794758825111,34322883532791051438265730071580752399⟩ := by decide +kernel
theorem chunk005_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 8 8 = some ⟨241888067411937396088532397158192385,13869590824797898175260557797647590401⟩ := by decide +kernel
theorem chunk005_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 16 8 = some ⟨2552622425045326812598951959146914,120796865420478940613957370842946427⟩ := by decide +kernel
theorem chunk005_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 24 8 = some ⟨401703121592891303905145786147,36629845941299621597809750597576⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk005_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 16 8 8 chunk005_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 8 8 16 chunk005_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 5 0 8 24 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA300B450
