import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 12 0 12 = some ⟨19923011686394154569421333273700329941,60558944719476993115404039681546795773⟩ := by decide +kernel
theorem chunk012_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 12 12 12 = some ⟨65211994492230457508555747496133941497,113467879224750830377460257093883229414⟩ := by decide +kernel
theorem chunk012_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 12 24 12 = some ⟨32841099074327373946299654560112852865,57712179230730397453067360395550758844⟩ := by decide +kernel
theorem chunk012_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 12 36 12 = some ⟨5900789874099535995752605663992433367,13907279767938061026098927575740886557⟩ := by decide +kernel
theorem chunk012_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 12 48 12 = some ⟨493895391942114596097192046547815601,1616206861724002101087582241954089185⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk012_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 12 36 12 12 chunk012_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 12 24 12 24 chunk012_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 12 12 12 36 chunk012_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 12 0 12 48 chunk012_00 h01
  exact h00
theorem chunk013_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 13 0 12 = some ⟨21222045887578204835064745993103394755,63763715366919761097846259781400057830⟩ := by decide +kernel
theorem chunk013_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 13 12 12 = some ⟨67609283079192153484382411957150838786,116520384836715931087498468699714154516⟩ := by decide +kernel
theorem chunk013_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 13 24 12 = some ⟨34194745934809794718890905993249071540,58096773375406906580210095235036567432⟩ := by decide +kernel
theorem chunk013_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 13 36 12 = some ⟨6062127980973595739737319359098422523,14075889250937766419521822890937902624⟩ := by decide +kernel
theorem chunk013_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 13 48 12 = some ⟨497292349589187896942036162991435525,1628348658848599365463868489506341598⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk013_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 13 36 12 12 chunk013_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 13 24 12 24 chunk013_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 13 12 12 36 chunk013_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 13 0 12 48 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
