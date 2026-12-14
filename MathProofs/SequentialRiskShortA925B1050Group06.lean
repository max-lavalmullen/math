import MathProofs.SequentialRiskShortA925B1050Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA925B1050
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 0 10 = some ⟨147562523808225860113348141068557186,40364039620808149676713781732476395735⟩ := by decide +kernel
theorem chunk012_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 10 10 = some ⟨41910428816173285778237153387343589,15371658217159829691283499311449622305⟩ := by decide +kernel
theorem chunk012_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 20 10 = some ⟨0,186575830754988142627024164682823125⟩ := by decide +kernel
theorem chunk012_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 30 10 = some ⟨0,178166028277146608468810905542029⟩ := by decide +kernel
theorem chunk012_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 40 10 = some ⟨0,24356030207163386584044568843⟩ := by decide +kernel
theorem chunk012_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 50 10 = some ⟨0,1025918623456947254110344⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk012_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 40 10 10 chunk012_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 30 10 20 chunk012_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 20 10 30 chunk012_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 10 10 40 chunk012_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 12 0 10 50 chunk012_00 h01
  exact h00
theorem chunk013_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 0 10 = some ⟨930139842018577455916487320834137624,53323034798243222986971697821210436978⟩ := by decide +kernel
theorem chunk013_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 10 10 = some ⟨252113028757498876819760948368822060,19078030899952276148869708978626346303⟩ := by decide +kernel
theorem chunk013_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 20 10 = some ⟨0,185461057092146485203233606040286782⟩ := by decide +kernel
theorem chunk013_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 30 10 = some ⟨0,138706462738727481823029071214011⟩ := by decide +kernel
theorem chunk013_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 40 10 = some ⟨0,15030265824781675440139015754⟩ := by decide +kernel
theorem chunk013_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 50 10 = some ⟨0,427560350866628517117643⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk013_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 40 10 10 chunk013_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 30 10 20 chunk013_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 20 10 30 chunk013_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 10 10 40 chunk013_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 13 0 10 50 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA925B1050
