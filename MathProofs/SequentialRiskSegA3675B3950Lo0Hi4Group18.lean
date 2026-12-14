import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 0 12 = some ⟨11882493062958398263514573464330988625,35865778375545764741549326063594639284⟩ := by decide +kernel
theorem chunk036_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 12 12 = some ⟨43895648862616987896815308880312228948,87573943016881921002252412744506689569⟩ := by decide +kernel
theorem chunk036_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 24 12 = some ⟨37160819541317758141469474926777908875,65455176885686970271054905874910730300⟩ := by decide +kernel
theorem chunk036_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 36 12 = some ⟨13509578743726584470591460021020923154,22146775000699966534647983569324551989⟩ := by decide +kernel
theorem chunk036_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 48 12 = some ⟨2230521778720767883590391528325511441,4214713791970769451974567892422922833⟩ := by decide +kernel
theorem chunk036_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 60 12 = some ⟨195979745047524390076048755932874624,484604429810655212901343242434966343⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk036_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 48 12 12 chunk036_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 36 12 24 chunk036_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 24 12 36 chunk036_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 12 12 48 chunk036_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 36 0 12 60 chunk036_00 h01
  exact h00
theorem chunk037_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 0 12 = some ⟨10912998739398328661128533169182841525,33389577085736180607216647068022781847⟩ := by decide +kernel
theorem chunk037_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 12 12 = some ⟨40722348616846583724341011858387348833,82918658630963998910610940539227166559⟩ := by decide +kernel
theorem chunk037_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 24 12 = some ⟨34954631649272845043878769298763857459,63270790597489342419041455554042725358⟩ := by decide +kernel
theorem chunk037_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 36 12 = some ⟨12800065432818526360589565056007134233,21448157062751823880683485322227305764⟩ := by decide +kernel
theorem chunk037_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 48 12 = some ⟨2132567071385553717302782255203101250,3972545846535777023476600251141978724⟩ := by decide +kernel
theorem chunk037_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 60 12 = some ⟨184965828087418680050288177231344118,453431343826362192921373751224454115⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk037_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 48 12 12 chunk037_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 36 12 24 chunk037_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 24 12 36 chunk037_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 12 12 48 chunk037_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 37 0 12 60 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
