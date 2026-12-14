import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 0 12 = some ⟨17089971577587930330689961098239600,1539689816846208355150705568056932519⟩ := by decide +kernel
theorem chunk030_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 12 12 = some ⟨62214824273715677686943485905620275,3256896799304349844045087418219733978⟩ := by decide +kernel
theorem chunk030_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 24 12 = some ⟨8203143606651988667597073938692856,167294532488387626593889138927509072⟩ := by decide +kernel
theorem chunk030_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 36 12 = some ⟨94650216848809015301355153125534,612703775494507571677340908570748⟩ := by decide +kernel
theorem chunk030_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 48 12 = some ⟨32664783747418650571581684891,855535252161971706654285201891⟩ := by decide +kernel
theorem chunk030_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 60 12 = some ⟨1076149654747091704245391,171041482028333288178821085⟩ := by decide +kernel
theorem chunk030_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 72 12 = some ⟨3799271470598309130,3726914463216056902403⟩ := by decide +kernel
theorem chunk030_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 84 12 = some ⟨1432806962521,8967706411592814⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk030_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 72 12 12 chunk030_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 60 12 24 chunk030_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 48 12 36 chunk030_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 36 12 48 chunk030_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 24 12 60 chunk030_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 12 12 72 chunk030_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 30 0 12 84 chunk030_00 h01
  exact h00
theorem chunk031_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 0 12 = some ⟨8869896063936408294511458849376914,1036880887565497033829361741165630496⟩ := by decide +kernel
theorem chunk031_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 12 12 = some ⟨35532448479202230336276042759902961,2448969426633730080656092135679813408⟩ := by decide +kernel
theorem chunk031_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 24 12 = some ⟨4893094931893103242784406978320712,129114883710953671522225321917614612⟩ := by decide +kernel
theorem chunk031_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 36 12 = some ⟨60703133792504013211255820023393,450472919680580314501884568547794⟩ := by decide +kernel
theorem chunk031_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 48 12 = some ⟨24615656866747020574408554018,581331778649903791725046752378⟩ := by decide +kernel
theorem chunk031_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 60 12 = some ⟨810814682162541936836201,119701800173763907160190494⟩ := by decide +kernel
theorem chunk031_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 72 12 = some ⟨2915038776402989497,2797440153509743133426⟩ := by decide +kernel
theorem chunk031_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 84 12 = some ⟨1117365353882,6956188198663916⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk031_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 72 12 12 chunk031_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 60 12 24 chunk031_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 48 12 36 chunk031_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 36 12 48 chunk031_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 24 12 60 chunk031_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 12 12 72 chunk031_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 31 0 12 84 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
