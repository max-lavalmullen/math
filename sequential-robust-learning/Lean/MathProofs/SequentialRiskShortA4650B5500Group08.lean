import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 0 12 = some ⟨11486208461688368781438362706535007882,68225513898300253470810391682183540993⟩ := by decide +kernel
theorem chunk016_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 12 12 = some ⟨13745975920155125685368481951469871420,41343426883093871788411006300738268820⟩ := by decide +kernel
theorem chunk016_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 24 12 = some ⟨619479710369564762269148308858487583,2689746887359122790144274593948178479⟩ := by decide +kernel
theorem chunk016_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 36 12 = some ⟨1536897126978304937370169022223242,23673966133199264089455898127266223⟩ := by decide +kernel
theorem chunk016_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 48 12 = some ⟨396799135111974548455429121899,21574126597879120914819681376156⟩ := by decide +kernel
theorem chunk016_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 60 12 = some ⟨11262286375900500545918512,2183132917747962298486495925⟩ := by decide +kernel
theorem chunk016_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 72 12 = some ⟨34151438235784187506,23841048102786063366380⟩ := by decide +kernel
theorem chunk016_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 84 12 = some ⟨11175718989915,28595224366906024⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk016_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 72 12 12 chunk016_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 60 12 24 chunk016_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 48 12 36 chunk016_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 36 12 48 chunk016_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 24 12 60 chunk016_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 12 12 72 chunk016_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 16 0 12 84 chunk016_00 h01
  exact h00
theorem chunk017_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 0 12 = some ⟨8638959762421594072320482252325482313,58320020480039419625556963862919882089⟩ := by decide +kernel
theorem chunk017_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 12 12 = some ⟨10933620454446731339283688005764298425,37740547976163925841500983400862445937⟩ := by decide +kernel
theorem chunk017_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 24 12 = some ⟨573515772491834323248324510366259930,2276101406062821987380332088258774469⟩ := by decide +kernel
theorem chunk017_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 36 12 = some ⟨1389861432970072127831288591389158,20557287500485937864627824136995809⟩ := by decide +kernel
theorem chunk017_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 48 12 = some ⟨366439408551212051936006477290,19540158878431870026316454346458⟩ := by decide +kernel
theorem chunk017_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 60 12 = some ⟨10219230005941735853081017,2074485038764862602397389072⟩ := by decide +kernel
theorem chunk017_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 72 12 = some ⟨32055526313227378482,23857267553277154330343⟩ := by decide +kernel
theorem chunk017_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 84 12 = some ⟨10614658018619,29503971469359740⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk017_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 72 12 12 chunk017_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 60 12 24 chunk017_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 48 12 36 chunk017_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 36 12 48 chunk017_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 24 12 60 chunk017_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 12 12 72 chunk017_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 17 0 12 84 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
