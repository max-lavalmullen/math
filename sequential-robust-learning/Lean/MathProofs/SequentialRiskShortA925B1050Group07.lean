import MathProofs.SequentialRiskShortA925B1050Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA925B1050
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 0 10 = some ⟨2738642237050239386612620609413603365,70785093037854176695342470340855953807⟩ := by decide +kernel
theorem chunk014_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 10 10 = some ⟨674961897355584511289605601608400525,24042157096934083911776055925506976759⟩ := by decide +kernel
theorem chunk014_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 20 10 = some ⟨9244099880435834222392696336452,193644358256503994997817388442089637⟩ := by decide +kernel
theorem chunk014_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 30 10 = some ⟨0,112438259522188207136735741731600⟩ := by decide +kernel
theorem chunk014_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 40 10 = some ⟨0,9600009517784841266926832387⟩ := by decide +kernel
theorem chunk014_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 50 10 = some ⟨0,174308832155231038646731⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk014_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 40 10 10 chunk014_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 30 10 20 chunk014_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 20 10 30 chunk014_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 10 10 40 chunk014_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 14 0 10 50 chunk014_00 h01
  exact h00
theorem chunk015_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 0 10 = some ⟨5751299413035698716382373477766277135,90910626905202867815078891460799083272⟩ := by decide +kernel
theorem chunk015_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 10 10 = some ⟨1400314619641158660065328572215970415,29925860292980989249295011927343460914⟩ := by decide +kernel
theorem chunk015_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 20 10 = some ⟨339968265466277424581335984785975,197118696092810940595785928646215542⟩ := by decide +kernel
theorem chunk015_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 30 10 = some ⟨0,90928098662665719645012325956771⟩ := by decide +kernel
theorem chunk015_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 40 10 = some ⟨0,6012176858475746369436454042⟩ := by decide +kernel
theorem chunk015_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 50 10 = some ⟨0,75390602454955958946373⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk015_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 40 10 10 chunk015_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 30 10 20 chunk015_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 20 10 30 chunk015_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 10 10 40 chunk015_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 15 0 10 50 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA925B1050
