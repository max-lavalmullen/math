import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk100_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 100 0 12 = some ⟨-152426094731409964823655629595099951199,-89948467579653782143185215491922148369⟩ := by decide +kernel
theorem chunk100_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 100 12 12 = some ⟨-51076303504683127178017757579182071027,-27922528983304650962154394390397977107⟩ := by decide +kernel

theorem row100 : row 100 = some (R 100) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk100_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 100 0 12 12 chunk100_00 h01
  exact h00
theorem chunk101_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 101 0 12 = some ⟨-156548644131290537240765233476518273032,-92520456413675568102693778424656096026⟩ := by decide +kernel
theorem chunk101_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 101 12 12 = some ⟨-53460880271746325710905859373867025782,-29318464737828183474455887099993427348⟩ := by decide +kernel

theorem row101 : row 101 = some (R 101) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk101_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 101 0 12 12 chunk101_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
