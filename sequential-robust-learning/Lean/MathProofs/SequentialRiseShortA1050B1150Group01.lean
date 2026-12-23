import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 0 12 = some ⟨-2308437325457394605078214698906876916,1833793538853977352637973556096302393⟩ := by decide +kernel
theorem chunk002_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 12 12 = some ⟨-4886013519762089610126645194600190384,3965069478640453512106394046533114733⟩ := by decide +kernel
theorem chunk002_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 24 12 = some ⟨-2007830107018499190929914839874151692,1568631242325512045712736865068910581⟩ := by decide +kernel
theorem chunk002_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 36 12 = some ⟨-233780865944269024359692290037088050,177446919895606125367866213198988740⟩ := by decide +kernel
theorem chunk002_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 48 12 = some ⟨-8829633959117157212539114679758099,6650064776487823011692099307411691⟩ := by decide +kernel
theorem chunk002_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 60 12 = some ⟨-110609888202337231246008737014635,81865942619132985561009072842138⟩ := by decide +kernel
theorem chunk002_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 72 12 = some ⟨-479073668877615205649188321974,356807372409675313334961556243⟩ := by decide +kernel
theorem chunk002_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 84 12 = some ⟨-713479088934073163848456628,530827753540107293902078396⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk002_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 72 12 12 chunk002_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 60 12 24 chunk002_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 48 12 36 chunk002_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 36 12 48 chunk002_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 24 12 60 chunk002_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 12 12 72 chunk002_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 2 0 12 84 chunk002_00 h01
  exact h00
theorem chunk003_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 0 12 = some ⟨-4492341419494404162872331661549990514,3332303024756025699064052686634689932⟩ := by decide +kernel
theorem chunk003_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 12 12 = some ⟨-9577876476951794945066382795074681940,6643389649526468216698247912310274922⟩ := by decide +kernel
theorem chunk003_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 24 12 = some ⟨-3641126207178126655730503733660096863,2416438136796195618454503908622182870⟩ := by decide +kernel
theorem chunk003_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 36 12 = some ⟨-381394673852761809134623464981591586,249288112408050669713835426714564052⟩ := by decide +kernel
theorem chunk003_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 48 12 = some ⟨-12527540335547799819013266300483415,8130227634241201207128408442509588⟩ := by decide +kernel
theorem chunk003_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 60 12 = some ⟨-132059635611095514725772676920809,87335957927050240326024464253019⟩ := by decide +kernel
theorem chunk003_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 72 12 = some ⟨-478479258901529626110247192328,324773428468827317388058422209⟩ := by decide +kernel
theorem chunk003_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 84 12 = some ⟨-604091245522125927927031440,416894762492652784428964315⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk003_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 72 12 12 chunk003_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 60 12 24 chunk003_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 48 12 36 chunk003_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 36 12 48 chunk003_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 24 12 60 chunk003_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 12 12 72 chunk003_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 3 0 12 84 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
