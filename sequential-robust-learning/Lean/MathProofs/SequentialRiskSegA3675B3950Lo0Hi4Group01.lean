import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 0 12 = some ⟨22237603842139782652311824983831673,467207805015105393511188122736512889⟩ := by decide +kernel
theorem chunk002_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 12 12 = some ⟨132960720089724789068810182895935074,1854483362373360943974254985496143553⟩ := by decide +kernel
theorem chunk002_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 24 12 = some ⟨157723511269365764438561089768995908,2071933589231395110936299024238289278⟩ := by decide +kernel
theorem chunk002_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 36 12 = some ⟨83378859872166833140663421090022221,1096455150673004071230966770171428494⟩ := by decide +kernel
theorem chunk002_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 48 12 = some ⟨23884833679219984842014403958258633,317571036241107615442243624597194370⟩ := by decide +kernel
theorem chunk002_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 60 12 = some ⟨3959383444355763888224822720933541,53742486517046795388164650011688023⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk002_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 48 12 12 chunk002_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 36 12 24 chunk002_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 24 12 36 chunk002_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 12 12 48 chunk002_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 2 0 12 60 chunk002_00 h01
  exact h00
theorem chunk003_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 0 12 = some ⟨99523245801755282229394085209016797,1009899351951022696023662159205467435⟩ := by decide +kernel
theorem chunk003_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 12 12 = some ⟨544584417884071727914528592807691827,3987310579335392367913232364176381353⟩ := by decide +kernel
theorem chunk003_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 24 12 = some ⟨629212752407543754006474232565376550,4368781811080146508533318818803520840⟩ := by decide +kernel
theorem chunk003_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 36 12 = some ⟨324708452821980146047544787915113798,2234245899510186676860390163248256841⟩ := by decide +kernel
theorem chunk003_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 48 12 = some ⟨90784124014347601006690043464899124,623817563603686589796361027869788390⟩ := by decide +kernel
theorem chunk003_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 60 12 = some ⟨14666610193575698427309846403676969,101383172323774335851000734572476126⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk003_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 48 12 12 chunk003_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 36 12 24 chunk003_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 24 12 36 chunk003_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 12 12 48 chunk003_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 3 0 12 60 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
