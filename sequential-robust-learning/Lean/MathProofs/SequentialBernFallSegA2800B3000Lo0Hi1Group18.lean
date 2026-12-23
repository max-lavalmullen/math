import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 36 0 12 = some ⟨783185788275475118057208417952288138,5271864796126057124388215856995093285⟩ := by decide +kernel
theorem chunk036_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 36 12 12 = some ⟨5927582447161210495700825793206971997,23762758887576731878286831633435732346⟩ := by decide +kernel
theorem chunk036_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 36 24 12 = some ⟨8889436933732806313973719870769331952,36572766067113248338946540248098997212⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk036_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 36 12 12 12 chunk036_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 36 0 12 24 chunk036_00 h01
  exact h00
theorem chunk037_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 37 0 12 = some ⟨278150508348498588335604134109922380,5057323913238989373863931726161186652⟩ := by decide +kernel
theorem chunk037_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 37 12 12 = some ⟨3618905466820704048371782325904583806,22455353385126449519355690894687349203⟩ := by decide +kernel
theorem chunk037_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 37 24 12 = some ⟨5256595307697297129966339395296948225,33372692295469353735399755982012860766⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk037_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 37 12 12 12 chunk037_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 37 0 12 24 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
