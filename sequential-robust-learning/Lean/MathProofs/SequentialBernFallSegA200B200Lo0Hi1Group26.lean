import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk052_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 52 0 12 = some ⟨-15547608362626058486291471551214659239,-7147717152049041534716011501635562326⟩ := by decide +kernel
theorem chunk052_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 52 12 12 = some ⟨-91517687685185566882592891886651234689,-59148738604496978609306638336781115280⟩ := by decide +kernel
theorem chunk052_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 52 24 12 = some ⟨-208225189594597581941283130126488552724,-146694802100435239446361572831146904028⟩ := by decide +kernel

theorem row052 : row 52 = some (R 52) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk052_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 52 12 12 12 chunk052_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 52 0 12 24 chunk052_00 h01
  exact h00
theorem chunk053_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 53 0 12 = some ⟨-15596390592512515139631142673951329661,-7090060196984293576369141118629177959⟩ := by decide +kernel
theorem chunk053_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 53 12 12 = some ⟨-91698431261645582858155020056859682842,-57641493027245045054377247449965468360⟩ := by decide +kernel
theorem chunk053_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 53 24 12 = some ⟨-207498296884212039262791165388721073849,-146479862322618692500829565595178297945⟩ := by decide +kernel

theorem row053 : row 53 = some (R 53) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk053_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 53 12 12 12 chunk053_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 53 0 12 24 chunk053_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
