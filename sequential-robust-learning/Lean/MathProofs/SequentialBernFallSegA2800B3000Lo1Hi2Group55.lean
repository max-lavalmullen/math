import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk110_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 110 0 12 = some ⟨-178715389648635272601338355473128149926,-82735215629105608074662113327858000984⟩ := by decide +kernel
theorem chunk110_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 110 12 12 = some ⟨-83281593601848967900313635438433762927,-37584003322544614375111207995463831978⟩ := by decide +kernel

theorem row110 : row 110 = some (R 110) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk110_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 110 0 12 12 chunk110_00 h01
  exact h00
theorem chunk111_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 111 0 12 = some ⟨-180160592418514469968064317396310147487,-83039160740284118628398933906046430535⟩ := by decide +kernel
theorem chunk111_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 111 12 12 = some ⟨-85296278294005705413019637297415237761,-38328062862252144421768148997818748605⟩ := by decide +kernel

theorem row111 : row 111 = some (R 111) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk111_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 111 0 12 12 chunk111_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
