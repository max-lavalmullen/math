import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk080_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 80 0 12 = some ⟨-83255748362859023774288809388371687377,-37794824778916168027110856928239456401⟩ := by decide +kernel
theorem chunk080_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 80 12 12 = some ⟨-22815560939829241179737666226436386203,-7823854992681602934529084059868188503⟩ := by decide +kernel

theorem row080 : row 80 = some (R 80) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk080_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 80 0 12 12 chunk080_00 h01
  exact h00
theorem chunk081_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 81 0 12 = some ⟨-87030316405734479854627019942881189916,-40221842204110734703920821722498526115⟩ := by decide +kernel
theorem chunk081_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 81 12 12 = some ⟨-24513916589947618650647743193764890187,-8951222962626376070251149949910114282⟩ := by decide +kernel

theorem row081 : row 81 = some (R 81) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk081_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 81 0 12 12 chunk081_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
