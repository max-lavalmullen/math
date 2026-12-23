import MathProofs.SequentialRiskShortA775B925Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA775B925
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 12 0 8 = some ⟨3794065974262100754413228417326891762,120781577730047735843118483775836639581⟩ := by decide +kernel
theorem chunk012_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 12 8 8 = some ⟨205890087639505992788083783326044691,31566001839455857465400696576937834184⟩ := by decide +kernel
theorem chunk012_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 12 16 8 = some ⟨0,80905331395816036711335573319265762⟩ := by decide +kernel
theorem chunk012_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 12 24 8 = some ⟨0,13835010372889057438772007023328⟩ := by decide +kernel
theorem chunk012_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 12 32 8 = some ⟨0,1365436668742655800241212937⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk012_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 12 24 8 8 chunk012_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 12 16 8 16 chunk012_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 12 8 8 24 chunk012_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 12 0 8 32 chunk012_00 h01
  exact h00
theorem chunk013_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 13 0 8 = some ⟨10827661590535173132629785369854434914,159240200788264553120361763996129086966⟩ := by decide +kernel
theorem chunk013_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 13 8 8 = some ⟨913671714438280016465846110385690501,41969966056929309064783706923397039048⟩ := by decide +kernel
theorem chunk013_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 13 16 8 = some ⟨0,85018084793458832641166670226330638⟩ := by decide +kernel
theorem chunk013_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 13 24 8 = some ⟨0,7565652958853757772838226576284⟩ := by decide +kernel
theorem chunk013_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 13 32 8 = some ⟨0,600099716671562765386418012⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h04 := chunk013_04
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 13 24 8 8 chunk013_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 13 16 8 16 chunk013_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 13 8 8 24 chunk013_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 14 40 13 0 8 32 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA775B925
