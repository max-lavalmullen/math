import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 0 12 = some ⟨0,27915707661867977393791954452719423⟩ := by decide +kernel
theorem chunk000_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 12 12 = some ⟨0,108557654238803909862317232899387346⟩ := by decide +kernel
theorem chunk000_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 24 12 = some ⟨0,124259920627109450018800577606688010⟩ := by decide +kernel
theorem chunk000_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 36 12 = some ⟨0,68728545903441196132204811425674944⟩ := by decide +kernel
theorem chunk000_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 48 12 = some ⟨0,21123046000987737247386815861612534⟩ := by decide +kernel
theorem chunk000_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 60 12 = some ⟨0,3836285730498182941297808292048306⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk000_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 48 12 12 chunk000_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 36 12 24 chunk000_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 24 12 36 chunk000_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 12 12 48 chunk000_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 0 0 12 60 chunk000_00 h01
  exact h00
theorem chunk001_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 0 12 = some ⟨928157533923733588257897515161660,161053484672003471345031443797592468⟩ := by decide +kernel
theorem chunk001_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 12 12 = some ⟨7341139176486159908001599231023928,636037000850724942813743718185644012⟩ := by decide +kernel
theorem chunk001_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 24 12 = some ⟨9727570566227343108417205754952576,720132122182679672738672211243320694⟩ := by decide +kernel
theorem chunk001_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 36 12 = some ⟨5463765979188972268084462445912664,390708769670722404767839226912471506⟩ := by decide +kernel
theorem chunk001_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 48 12 = some ⟨1573193852324989760622886057042463,117281373881410219994653709754531210⟩ := by decide +kernel
theorem chunk001_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 60 12 = some ⟨266273835629955478979115111791803,20620839253166970868100429162873399⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk001_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 48 12 12 chunk001_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 36 12 24 chunk001_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 24 12 36 chunk001_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 12 12 48 chunk001_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 1 0 12 60 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
