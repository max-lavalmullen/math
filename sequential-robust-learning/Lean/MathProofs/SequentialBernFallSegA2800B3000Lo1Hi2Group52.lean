import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk104_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 104 0 12 = some ⟨-165538742441693297477818407334657322351,-79319423725834385669044573965736790039⟩ := by decide +kernel
theorem chunk104_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 104 12 12 = some ⟨-70451128048205175201729422622064510802,-32719439328154209229941606848171750089⟩ := by decide +kernel

theorem row104 : row 104 = some (R 104) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk104_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 104 0 12 12 chunk104_00 h01
  exact h00
theorem chunk105_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 105 0 12 = some ⟨-167869175034425454410586166455931379406,-79985118155008951885081063682033757231⟩ := by decide +kernel
theorem chunk105_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 105 12 12 = some ⟨-72443734458423724273476826472347938865,-33530985706582461194118227711448728156⟩ := by decide +kernel

theorem row105 : row 105 = some (R 105) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk105_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 105 0 12 12 chunk105_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
