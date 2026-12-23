import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 12 0 12 = some ⟨-4882842662056391754705247612989775885,-3208173930209457026175711675588280156⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 12 12 12 = some ⟨-5276410041011610162225152425599345834,-3512685973931109018954814434071928762⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 12 24 12 = some ⟨-5035108372145838031492292156105274951,-3377317403205021605605592982744048049⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 12 36 12 = some ⟨-4282854949575230993561757559860259801,-2881491361334752148777320174956653603⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk012_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 12 24 12 12 chunk012_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 12 12 12 24 chunk012_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 12 0 12 36 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 13 0 12 = some ⟨-6036387701694288338184421086830179826,-4068419211858084362867619293144161556⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 13 12 12 = some ⟨-6525922658227033732848926408593352535,-4447524481526995261570697877118981579⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 13 24 12 = some ⟨-6227447076152216737795398859069715136,-4258602728949087153050486098350743834⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 13 36 12 = some ⟨-5290123027905144697814226565078098952,-3635473821848352184306884705166652888⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk013_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 13 24 12 12 chunk013_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 13 12 12 24 chunk013_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 13 0 12 36 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
