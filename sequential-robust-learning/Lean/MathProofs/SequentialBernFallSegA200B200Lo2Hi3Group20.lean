import MathProofs.SequentialBernFallSegA200B200Lo2Hi3Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk040_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 40 0 12 = some ⟨-140672393189130436871793449208247649792,-110427415292425053131546159156889444019⟩ := by decide +kernel
theorem chunk040_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 40 12 12 = some ⟨-77162049645783461879481526521823474175,-60949439480767063139041507087123344823⟩ := by decide +kernel
theorem chunk040_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 40 24 12 = some ⟨-35992912630683034573661590737736665306,-28474703192219675982996466655775069464⟩ := by decide +kernel

theorem row040 : row 40 = some (R 40) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk040_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 40 12 12 12 chunk040_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 40 0 12 24 chunk040_00 h01
  exact h00
theorem chunk041_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 41 0 12 = some ⟨-146500074977721503057501004765032819415,-115411546532256153144521498589964272318⟩ := by decide +kernel
theorem chunk041_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 41 12 12 = some ⟨-80310647147142050651535772792840799109,-63541058632798653071232209690696618343⟩ := by decide +kernel
theorem chunk041_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 41 24 12 = some ⟨-37321538512303686068931209971625277267,-29572283969239012010301972882675296282⟩ := by decide +kernel

theorem row041 : row 41 = some (R 41) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk041_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 41 12 12 12 chunk041_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 3 64 36 41 0 12 24 chunk041_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo2Hi3
