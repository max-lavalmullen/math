import MathProofs.SequentialRiskShortA925B1050Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA925B1050
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 0 10 = some ⟨0,20847661210022928962093793697811280669⟩ := by decide +kernel
theorem chunk010_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 10 10 = some ⟨0,9212499507038448978338132157110670003⟩ := by decide +kernel
theorem chunk010_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 20 10 = some ⟨0,173037198655217607560851841894152392⟩ := by decide +kernel
theorem chunk010_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 30 10 = some ⟨0,275772705293627833818926843809072⟩ := by decide +kernel
theorem chunk010_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 40 10 = some ⟨0,73811864678041201048564373558⟩ := by decide +kernel
theorem chunk010_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 50 10 = some ⟨0,5304201493034677189308067⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk010_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 40 10 10 chunk010_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 30 10 20 chunk010_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 20 10 30 chunk010_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 10 10 40 chunk010_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 10 0 10 50 chunk010_00 h01
  exact h00
theorem chunk011_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 0 10 = some ⟨89842321962040791718946239087661,29472463726920253104554507256577535168⟩ := by decide +kernel
theorem chunk011_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 10 10 = some ⟨0,11996712100023117530158911042090051081⟩ := by decide +kernel
theorem chunk011_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 20 10 = some ⟨0,179872428169995429666743047187515561⟩ := by decide +kernel
theorem chunk011_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 30 10 = some ⟨0,221297462970409856778689806432371⟩ := by decide +kernel
theorem chunk011_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 40 10 = some ⟨0,39279024221206141393884320386⟩ := by decide +kernel
theorem chunk011_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 50 10 = some ⟨0,2286070055088188916082259⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk011_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 40 10 10 chunk011_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 30 10 20 chunk011_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 20 10 30 chunk011_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 10 10 40 chunk011_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 11 0 10 50 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA925B1050
