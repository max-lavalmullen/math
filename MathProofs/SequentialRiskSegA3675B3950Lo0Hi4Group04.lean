import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 0 12 = some ⟨2288092508286714826517619467958361592,8591883112228124984295089520529618523⟩ := by decide +kernel
theorem chunk008_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 12 12 = some ⟨11042505228091365761432436965498130769,30416837586840366195920393691667176709⟩ := by decide +kernel
theorem chunk008_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 24 12 = some ⟨11270302189477800199789143907365191080,28487413946341208052438190335480066603⟩ := by decide +kernel
theorem chunk008_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 36 12 = some ⟨4956004673000747602199101838655282489,12355613443403575360096969822266866436⟩ := by decide +kernel
theorem chunk008_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 48 12 = some ⟨1156877934653446947112734960138530229,2968720772753928203322155365320665397⟩ := by decide +kernel
theorem chunk008_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 60 12 = some ⟨155034561974402230355718557490494124,428342296504994106039847196801349091⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk008_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 48 12 12 chunk008_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 36 12 24 chunk008_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 24 12 36 chunk008_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 12 12 48 chunk008_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 8 0 12 60 chunk008_00 h01
  exact h00
theorem chunk009_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 0 12 = some ⟨3164016066277531530070562715502373874,11107095071710352050302413110309351480⟩ := by decide +kernel
theorem chunk009_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 12 12 = some ⟨15176362146599755831848200985828466401,38110296314215415228229921691730329413⟩ := by decide +kernel
theorem chunk009_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 24 12 = some ⟨14965412834198820700012005387321330381,34631619370918865595298210321069136037⟩ := by decide +kernel
theorem chunk009_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 36 12 = some ⟨6383373991430770755556692056578398313,14607871516862661353865723937374517958⟩ := by decide +kernel
theorem chunk009_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 48 12 = some ⟨1434966960284089658842247040509662337,3455277288550637341414060552582479411⟩ := by decide +kernel
theorem chunk009_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 60 12 = some ⟨186287128536199301237407312665747547,491519926132210490988773226117290200⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk009_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 48 12 12 chunk009_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 36 12 24 chunk009_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 24 12 36 chunk009_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 12 12 48 chunk009_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 9 0 12 60 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
