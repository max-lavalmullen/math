import MathProofs.SequentialBernFallSegA200B200Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 0 0 12 = some ⟨-6369432729747617847379721569811598,1357269245372312332370466914862079⟩ := by decide +kernel
theorem chunk000_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 0 12 12 = some ⟨-3932905339998905528189767818789129,909530537479380652420726965216231⟩ := by decide +kernel
theorem chunk000_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 0 24 12 = some ⟨-2099586694999366066030770319163339,515305105019847824573497895877607⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk000_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 0 12 12 12 chunk000_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 0 0 12 24 chunk000_00 h01
  exact h00
theorem chunk001_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 1 0 12 = some ⟨-47654313833574726174180945906892714,-2946109936620748674162738703585872⟩ := by decide +kernel
theorem chunk001_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 1 12 12 = some ⟨-29197236272493409596200765133122933,-1867348391248375798504337710947005⟩ := by decide +kernel
theorem chunk001_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 1 24 12 = some ⟨-15234351277029384487493805807138888,-1012758791835692613060283314996400⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk001_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 1 12 12 12 chunk001_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 1 0 12 24 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
