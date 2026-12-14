import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk076_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 76 0 12 = some ⟨-67895909698893657499743110112788732185,-27878671539492828870829180115583155570⟩ := by decide +kernel
theorem chunk076_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 76 12 12 = some ⟨-16155402765578382665244488419805664602,-3240172820898064490093053924180466075⟩ := by decide +kernel

theorem row076 : row 76 = some (R 76) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk076_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 76 0 12 12 chunk076_00 h01
  exact h00
theorem chunk077_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 77 0 12 = some ⟨-71669293668956282584880400477182857941,-30307955621263236259204341843628721500⟩ := by decide +kernel
theorem chunk077_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 77 12 12 = some ⟨-17747105670267950967824702832746341535,-4389118161866813375014138051805789073⟩ := by decide +kernel

theorem row077 : row 77 = some (R 77) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk077_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 77 0 12 12 chunk077_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
