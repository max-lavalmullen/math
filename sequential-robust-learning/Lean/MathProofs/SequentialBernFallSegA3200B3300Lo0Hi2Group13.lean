import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 26 0 12 = some ⟨3165802685090711518973834384086852451,8913206382765616497679277996678496974⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 26 12 12 = some ⟨14220795926980592359746207304669515061,32643279062310676188169744302343749050⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 26 24 12 = some ⟨16477120162541493882233724850209005043,35254820278102678250088257959119790028⟩ := by decide +kernel
theorem chunk026_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 26 36 12 = some ⟨12810330698804127903440938060320956901,25034424544219821203813225166631647875⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk026_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 26 24 12 12 chunk026_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 26 12 12 24 chunk026_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 26 0 12 36 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 27 0 12 = some ⟨2548625816538217312190590162685284178,8725906377252045097006839566456497663⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 27 12 12 = some ⟨11899900779884768263842834080538540505,30855350464675854128373191508165808298⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 27 24 12 = some ⟨14724861926296724600686855710175089941,33059625297512075508461974578821314621⟩ := by decide +kernel
theorem chunk027_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 27 36 12 = some ⟨12199269583790216027537349308868709136,24006725275745459659595392382741105110⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk027_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 27 24 12 12 chunk027_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 27 12 12 24 chunk027_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 27 0 12 36 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
