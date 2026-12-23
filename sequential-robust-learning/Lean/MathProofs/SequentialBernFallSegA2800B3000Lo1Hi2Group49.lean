import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk098_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 98 0 12 = some ⟨-148532446885704880926886642975711620977,-72969064434999005513939712287728311420⟩ := by decide +kernel
theorem chunk098_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 98 12 12 = some ⟨-57793593228116725324734453037919282395,-27198091291813987076926242297420164539⟩ := by decide +kernel

theorem row098 : row 98 = some (R 98) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk098_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 98 0 12 12 chunk098_00 h01
  exact h00
theorem chunk099_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 99 0 12 = some ⟨-151568907250950031818725647395940876615,-74053870722976621537425056493103121360⟩ := by decide +kernel
theorem chunk099_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 99 12 12 = some ⟨-59897312117400254998061317687276735529,-28052357570200273193106779907756370763⟩ := by decide +kernel

theorem row099 : row 99 = some (R 99) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk099_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 99 0 12 12 chunk099_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
