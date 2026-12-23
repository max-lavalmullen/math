import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk088_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 88 0 12 = some ⟨-98184476100451142743943019085561454393,-54452636641289579804716864093941525286⟩ := by decide +kernel
theorem chunk088_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 88 12 12 = some ⟨-25326750236516297812926846900986745168,-11661844380950754038442501167648626664⟩ := by decide +kernel

theorem row088 : row 88 = some (R 88) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk088_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 88 0 12 12 chunk088_00 h01
  exact h00
theorem chunk089_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 89 0 12 = some ⟨-102677953608801314945290639084537538305,-57634888750519296695024123836727269583⟩ := by decide +kernel
theorem chunk089_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 89 12 12 = some ⟨-27302679100385052326519407253271890501,-12953716432095490767382955619936159776⟩ := by decide +kernel

theorem row089 : row 89 = some (R 89) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk089_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 89 0 12 12 chunk089_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
