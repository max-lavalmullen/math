import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 0 12 = some ⟨961250248114873784795914128548286287,4491916240992612509003057310503031601⟩ := by decide +kernel
theorem chunk006_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 12 12 = some ⟨4868132451036010536887149642050997992,16866590760810472925917731385926022117⟩ := by decide +kernel
theorem chunk006_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 24 12 = some ⟨5237986315962009871385665361860861808,16863901270189953090747786787481511890⟩ := by decide +kernel
theorem chunk006_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 36 12 = some ⟨2482146949292104650674932874747817308,7761451642310237877074260267132660811⟩ := by decide +kernel
theorem chunk006_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 48 12 = some ⟨624562782278030537068994303556109365,1961831092672877193588574315236118216⟩ := by decide +kernel
theorem chunk006_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 60 12 = some ⟨90092460248982931510356315272258063,292303034764100168989483716603689889⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk006_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 48 12 12 chunk006_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 36 12 24 chunk006_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 24 12 36 chunk006_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 12 12 48 chunk006_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 6 0 12 60 chunk006_00 h01
  exact h00
theorem chunk007_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 0 12 = some ⟨1558105929273080165465276817735485466,6346315067114482753813520363961903272⟩ := by decide +kernel
theorem chunk007_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 12 12 = some ⟨7632112575777918487391695119570901911,23216166872661563881075199737814311425⟩ := by decide +kernel
theorem chunk007_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 24 12 = some ⟨7975252822420695753710917706682910486,22455743760032654909098598077629118475⟩ := by decide +kernel
theorem chunk007_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 36 12 = some ⟨3644760021208540154880386102598782029,10028076428930055925934671537125475646⟩ := by decide +kernel
theorem chunk007_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 48 12 = some ⟨881972514532498123313149783435738290,2462758887970348603301833829013919297⟩ := by decide +kernel
theorem chunk007_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 60 12 = some ⟨122273601403951775541847961898736602,360674931382418924001986857040682417⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk007_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 48 12 12 chunk007_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 36 12 24 chunk007_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 24 12 36 chunk007_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 12 12 48 chunk007_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 7 0 12 60 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
