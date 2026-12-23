import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk056_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 56 0 12 = some ⟨-214133624491231179677948946116348263970,-173003512718809819937529576442349260186⟩ := by decide +kernel
theorem chunk056_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 56 12 12 = some ⟨-228935551843094320453173602322242368574,-187625506361960873711131895249752264295⟩ := by decide +kernel
theorem chunk056_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 56 24 12 = some ⟨-212108786317647301983262799315900378663,-175542174070249469486745420177482445582⟩ := by decide +kernel
theorem chunk056_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 56 36 12 = some ⟨-173723368674082833473779775191628657769,-144592501970854749960291430092836522850⟩ := by decide +kernel

theorem row056 : row 56 = some (R 56) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk056_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 56 24 12 12 chunk056_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 56 12 12 24 chunk056_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 56 0 12 36 chunk056_00 h01
  exact h00
theorem chunk057_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 57 0 12 = some ⟨-220007943494012647460570242454753768318,-178264007804158031790570449813212536506⟩ := by decide +kernel
theorem chunk057_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 57 12 12 = some ⟨-236045878139623534648986953214825301746,-193744908968761271301838948387484494120⟩ := by decide +kernel
theorem chunk057_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 57 24 12 = some ⟨-218952383639108515501861762875669852064,-181501392037978165537621747441285762614⟩ := by decide +kernel
theorem chunk057_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 57 36 12 = some ⟨-179342596454502538883291025114154176686,-149529844345666248549833530981771497056⟩ := by decide +kernel

theorem row057 : row 57 = some (R 57) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk057_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 57 24 12 12 chunk057_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 57 12 12 24 chunk057_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 57 0 12 36 chunk057_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
