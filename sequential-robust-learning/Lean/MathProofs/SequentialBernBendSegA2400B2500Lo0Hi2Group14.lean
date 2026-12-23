import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 28 0 12 = some ⟨-51965984831181868073077628640346874404,-8016437085415582183925370711880271458⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 28 12 12 = some ⟨-163066003980494134396508073344364529561,-48043077465163146552738551301212755144⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 28 24 12 = some ⟨-122602409806256228223180321047515025202,-51429624108646959225444984672808809074⟩ := by decide +kernel
theorem chunk028_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 28 36 12 = some ⟨-44786810105458346571191667874380466808,-20201223740222535318374537822403794134⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk028_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 28 24 12 12 chunk028_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 28 12 12 24 chunk028_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 28 0 12 36 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 29 0 12 = some ⟨-56208171216938357108765080154793370947,-9100880983722636622008534962325522598⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 29 12 12 = some ⟨-173514592516636976832428152881927981631,-51536553972593967335997069457411261967⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 29 24 12 = some ⟨-128651235084241655494144474105061876514,-54726509806771339024150309474614167256⟩ := by decide +kernel
theorem chunk029_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 29 36 12 = some ⟨-46844503330637437527941501174080757316,-22135691135765334745847923240476094628⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk029_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 29 24 12 12 chunk029_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 29 12 12 24 chunk029_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 29 0 12 36 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
