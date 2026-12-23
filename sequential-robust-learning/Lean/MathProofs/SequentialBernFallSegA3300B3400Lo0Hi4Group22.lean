import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 0 12 = some ⟨-38280727578732023891685523763703729412,-13048873523768144611405114621425078973⟩ := by decide +kernel
theorem chunk044_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 12 12 = some ⟨-108520937269503305323909372984728655004,-48321229104433196949653919916871362406⟩ := by decide +kernel
theorem chunk044_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 24 12 = some ⟨-74635368746429041846863769863562746629,-30930028133764289107155224013937689469⟩ := by decide +kernel
theorem chunk044_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 36 12 = some ⟨-13820002735127256123352117317389332671,-4890188856571413098903009929479511047⟩ := by decide +kernel
theorem chunk044_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 48 12 = some ⟨-588093790405962343564486998851508135,-68784478712493545306976955732776957⟩ := by decide +kernel
theorem chunk044_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 60 12 = some ⟨14738732382895611405230032945617207,63473352699225551466196580798744085⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk044_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 48 12 12 chunk044_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 36 12 24 chunk044_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 24 12 36 chunk044_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 12 12 48 chunk044_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 44 0 12 60 chunk044_00 h01
  exact h00
theorem chunk045_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 0 12 = some ⟨-35373397752017194489460655416615267799,-12027578548037712596464958287089740803⟩ := by decide +kernel
theorem chunk045_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 12 12 = some ⟨-104732687042261813291394458037143711754,-46094980257328834465048455642509782928⟩ := by decide +kernel
theorem chunk045_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 24 12 = some ⟨-75808455771738250153231932065272283515,-30865304603306356679927560697542649986⟩ := by decide +kernel
theorem chunk045_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 36 12 = some ⟨-14542830124833328350578018142219989461,-5101766885652598293580955083201504278⟩ := by decide +kernel
theorem chunk045_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 48 12 = some ⟨-687486508721137946899732461312320429,-127448643400563239519234542102569596⟩ := by decide +kernel
theorem chunk045_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 60 12 = some ⟨10602471860138160567140826074632970,51822718370929415155462477395621824⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk045_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 48 12 12 chunk045_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 36 12 24 chunk045_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 24 12 36 chunk045_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 12 12 48 chunk045_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 45 0 12 60 chunk045_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
