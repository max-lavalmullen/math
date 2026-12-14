import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 4 0 12 = some ⟨53739580862653058270755747275809369,253528774737565818758664737508649477⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 4 12 12 = some ⟨343620992339541181100685151528564271,1252275665733961286662173175688294550⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 4 24 12 = some ⟨565172985252612090460064029715173813,2044988934663291757176294908412314762⟩ := by decide +kernel
theorem chunk004_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 4 36 12 = some ⟨498482914890040778001591996882609453,1888248875446763075723528720811233629⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk004_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 4 24 12 12 chunk004_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 4 12 12 24 chunk004_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 4 0 12 36 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 5 0 12 = some ⟨112378315633083486687051392647612002,420640926550402416726405855908354957⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 5 12 12 = some ⟨681827438116107621045708774142541490,2075284901402357342169369726515585395⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 5 24 12 = some ⟨1097292498733739882356210242699305381,3361142776736760187807941055971095503⟩ := by decide +kernel
theorem chunk005_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 5 36 12 = some ⟨950356494519719650203679300747418247,3068579676817106207168842529987469904⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk005_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 5 24 12 12 chunk005_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 5 12 12 24 chunk005_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 5 0 12 36 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
