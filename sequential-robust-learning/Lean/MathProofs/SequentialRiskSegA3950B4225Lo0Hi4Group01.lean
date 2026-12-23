import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 2 0 12 = some ⟨159639525048390712691910827246602098,2616486353751376602848803566355704043⟩ := by decide +kernel
theorem chunk002_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 2 12 12 = some ⟨697945533823637578256845656645032525,8756921223373320048412357915073110751⟩ := by decide +kernel
theorem chunk002_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 2 24 12 = some ⟨548908017813212871702278272630720827,6587901896127861814468398328968599909⟩ := by decide +kernel
theorem chunk002_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 2 36 12 = some ⟨160388295345131142150509192480764155,1902354313079572923964551166269549064⟩ := by decide +kernel
theorem chunk002_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 2 48 12 = some ⟨20899088197166086925814921357467513,248719895401644012773360538438255616⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk002_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 2 36 12 12 chunk002_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 2 24 12 24 chunk002_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 2 12 12 36 chunk002_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 2 0 12 48 chunk002_00 h01
  exact h00
theorem chunk003_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 3 0 12 = some ⟨651636494955055528806646452237114627,5508116748176067005743911751512240421⟩ := by decide +kernel
theorem chunk003_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 3 12 12 = some ⟨2700233239413508041385003988615125722,17644495200014730036005598418293976992⟩ := by decide +kernel
theorem chunk003_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 3 24 12 = some ⟨2018478332061077083798828459482580583,12411191619295138086319303063306987727⟩ := by decide +kernel
theorem chunk003_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 3 36 12 = some ⟨555981663384671282059950328389026836,3348171838260500020367856890103641650⟩ := by decide +kernel
theorem chunk003_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 3 48 12 = some ⟨67363087898635924610689844636627223,417176933998749364439427682890531106⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk003_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 3 36 12 12 chunk003_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 3 24 12 24 chunk003_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 3 12 12 36 chunk003_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 3 0 12 48 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
