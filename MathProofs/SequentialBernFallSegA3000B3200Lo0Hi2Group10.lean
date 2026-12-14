import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 0 12 = some ⟨2497323828452605633393539507178416902,5688620521162452535765243482980438303⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 12 12 = some ⟨13925287269852644819119833707100701243,27310080966553003626397061355514330655⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 24 12 = some ⟨21328291211795786902070920527031311498,42615454265849749092828726640679670388⟩ := by decide +kernel
theorem chunk020_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 36 12 = some ⟨18895734809666668848108936105718013186,40500972819047169392562371378898574063⟩ := by decide +kernel
theorem chunk020_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 48 12 = some ⟨12620401924946301123701012799662648886,27831720920599996990026490549706624702⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk020_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 36 12 12 chunk020_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 24 12 24 chunk020_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 12 12 36 chunk020_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 20 0 12 48 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 0 12 = some ⟨2675054227663915253237570391863334867,6065942616063065643092823809837899330⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 12 12 = some ⟨14600155084505599741616222208832256611,28821833779761292325676990279047882028⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 24 12 = some ⟨21930307012917372887837318184356843197,44023900404207291885287080810187119426⟩ := by decide +kernel
theorem chunk021_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 36 12 = some ⟨19236909044913795133265598252202190455,41297609250518736369323210779406102381⟩ := by decide +kernel
theorem chunk021_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 48 12 = some ⟨12905394660896264522185739426419610145,28160542078420482036320485163976868927⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk021_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 36 12 12 chunk021_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 24 12 24 chunk021_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 12 12 36 chunk021_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 21 0 12 48 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
