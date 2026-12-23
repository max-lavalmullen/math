import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 24 0 12 = some ⟨-30799799442681034091137719085988174175,-23651051877727797035650963513182693970⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 24 12 12 = some ⟨-33008353370080928224338803997697929161,-25488688658257919737952624357943345913⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 24 24 12 = some ⟨-30992752923569908576959211700121782903,-24093760879458427405981461704269876738⟩ := by decide +kernel
theorem chunk024_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 24 36 12 = some ⟨-26077259615386318183918314803470680420,-20284295134378465055883352047856908081⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk024_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 24 24 12 12 chunk024_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 24 12 12 24 chunk024_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 24 0 12 36 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 25 0 12 = some ⟨-34312741221855509889317328173261675737,-26377100989723639048443478762545984062⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 25 12 12 = some ⟨-36716413686648375349000194926127899468,-28533752755496319576657106610765792822⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 25 24 12 = some ⟨-34467976093423089566747694291788422749,-26893042182050137858955372061991331615⟩ := by decide +kernel
theorem chunk025_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 25 36 12 = some ⟨-28904300462302324859478930681525732670,-22623161469927318037162979927892874077⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk025_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 25 24 12 12 chunk025_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 25 12 12 24 chunk025_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 25 0 12 36 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
