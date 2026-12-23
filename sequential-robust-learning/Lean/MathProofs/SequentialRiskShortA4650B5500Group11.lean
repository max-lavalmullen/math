import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 0 12 = some ⟨1320538100515346469295768084644668700,20290356055747129277097503393080392806⟩ := by decide +kernel
theorem chunk022_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 12 12 = some ⟨2354593894575226024771447792608198709,19839497722592641387013053998226284433⟩ := by decide +kernel
theorem chunk022_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 24 12 = some ⟨212384800225432021156024360480961616,903985617103070525970411353991372767⟩ := by decide +kernel
theorem chunk022_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 36 12 = some ⟨684000702852156045856557127608397,7624849666163860792505039073313238⟩ := by decide +kernel
theorem chunk022_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 48 12 = some ⟨185499106047392964914390816775,9099499918913482894665923953522⟩ := by decide +kernel
theorem chunk022_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 60 12 = some ⟨5591823251960224065229883,1221069944676868458189451636⟩ := by decide +kernel
theorem chunk022_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 72 12 = some ⟨18090295336000621386,17915558889731460595774⟩ := by decide +kernel
theorem chunk022_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 84 12 = some ⟨6328072715907,28677794448582992⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk022_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 72 12 12 chunk022_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 60 12 24 chunk022_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 48 12 36 chunk022_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 36 12 48 chunk022_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 24 12 60 chunk022_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 12 12 72 chunk022_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 22 0 12 84 chunk022_00 h01
  exact h00
theorem chunk023_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 0 12 = some ⟨842706891797688154912956804270667514,15736103606153641730025210736899859228⟩ := by decide +kernel
theorem chunk023_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 12 12 = some ⟨1630626271014713558550323986973259610,16989779154872489752025197309161313273⟩ := by decide +kernel
theorem chunk023_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 24 12 = some ⟨154731186870118367269651465725499964,775822475076508458095776751349393087⟩ := by decide +kernel
theorem chunk023_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 36 12 = some ⟨572813514481707523404458708690901,5953004833625655123345409084778448⟩ := by decide +kernel
theorem chunk023_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 48 12 = some ⟨157583369741625799517496527911,7446784800251593238291445787861⟩ := by decide +kernel
theorem chunk023_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 60 12 = some ⟨4792426050393928421552469,1052667229031660871390462408⟩ := by decide +kernel
theorem chunk023_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 72 12 = some ⟨15664406648253014957,16137112763971939569015⟩ := by decide +kernel
theorem chunk023_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 84 12 = some ⟨5474189272999,27547706944132612⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk023_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 72 12 12 chunk023_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 60 12 24 chunk023_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 48 12 36 chunk023_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 36 12 48 chunk023_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 24 12 60 chunk023_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 12 12 72 chunk023_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 23 0 12 84 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
