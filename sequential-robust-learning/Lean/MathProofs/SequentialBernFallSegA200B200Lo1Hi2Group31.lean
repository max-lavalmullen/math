import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk062_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 62 0 12 = some ⟨-250532058274970223812228007737143942594,-201310876786104483512634150290274281874⟩ := by decide +kernel
theorem chunk062_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 62 12 12 = some ⟨-271111687151084610773948242394170586494,-221648008429571614971178893989835134948⟩ := by decide +kernel
theorem chunk062_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 62 24 12 = some ⟨-253620253749118385611192705435637219047,-209736956816706429358076263381190583383⟩ := by decide +kernel
theorem chunk062_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 62 36 12 = some ⟨-208418703894249063147650093918175066425,-173613031152436383965141491985221530606⟩ := by decide +kernel

theorem row062 : row 62 = some (R 62) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk062_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 62 24 12 12 chunk062_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 62 12 12 24 chunk062_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 62 0 12 36 chunk062_00 h01
  exact h00
theorem chunk063_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 63 0 12 = some ⟨-255919775143266403481843204434895515595,-205679021711637292629124328522648540643⟩ := by decide +kernel
theorem chunk063_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 63 12 12 = some ⟨-278351739800366646377053824721002852028,-226832959715202506428258439779729097168⟩ := by decide +kernel
theorem chunk063_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 63 24 12 = some ⟨-260294924891672873052313993402513878410,-215195662996102263610343273279509381650⟩ := by decide +kernel
theorem chunk063_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 63 36 12 = some ⟨-213857540883322513791344958632732100156,-178222288408901565094250160479128448136⟩ := by decide +kernel

theorem row063 : row 63 = some (R 63) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk063_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 63 24 12 12 chunk063_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 63 12 12 24 chunk063_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 63 0 12 36 chunk063_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
