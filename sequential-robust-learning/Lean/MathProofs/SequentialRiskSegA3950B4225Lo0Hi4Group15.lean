import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 30 0 12 = some ⟨2028707740373646173780817787047570319,9273354144856495753356944593517403831⟩ := by decide +kernel
theorem chunk030_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 30 12 12 = some ⟨8615388213218121574254929867279881295,30380267240443756436684376092930619995⟩ := by decide +kernel
theorem chunk030_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 30 24 12 = some ⟨6531460735784573554092285027368830988,22156984800299719619730617925193217823⟩ := by decide +kernel
theorem chunk030_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 30 36 12 = some ⟨1399994617467804249281343777155453597,4335281872245758228112789347525581517⟩ := by decide +kernel
theorem chunk030_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 30 48 12 = some ⟨119238034983562284390487458852061381,328156943090853034316827775310612871⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk030_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 30 36 12 12 chunk030_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 30 24 12 24 chunk030_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 30 12 12 36 chunk030_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 30 0 12 48 chunk030_00 h01
  exact h00
theorem chunk031_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 31 0 12 = some ⟨1511534712120250653895358587429828461,7255805361380729703065923487376236116⟩ := by decide +kernel
theorem chunk031_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 31 12 12 = some ⟨6836435121909434715023891699263251792,25684555925637943999414270989724613702⟩ := by decide +kernel
theorem chunk031_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 31 24 12 = some ⟨5383374547688593967409806763466033313,19586972721080511309161343087501884854⟩ := by decide +kernel
theorem chunk031_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 31 36 12 = some ⟨1155215681873771887057830687447584058,3841818454937167693287659013175468856⟩ := by decide +kernel
theorem chunk031_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 31 48 12 = some ⟨98817753512671111800676656087815854,283149020143367503244318916836863879⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk031_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 31 36 12 12 chunk031_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 31 24 12 24 chunk031_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 31 12 12 36 chunk031_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 31 0 12 48 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
