import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk082_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 82 0 12 = some ⟨-71582344600216133208329460809621763537,-35548421793672055229419577517824666995⟩ := by decide +kernel
theorem chunk082_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 82 12 12 = some ⟨-14605394053020835999366210353574549965,-4026415205331934678410320382273549183⟩ := by decide +kernel

theorem row082 : row 82 = some (R 82) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk082_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 82 0 12 12 chunk082_00 h01
  exact h00
theorem chunk083_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 83 0 12 = some ⟨-76105666739758437807600145959798430941,-38679663923277338152225631385031488956⟩ := by decide +kernel
theorem chunk083_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 83 12 12 = some ⟨-16325061236169348044303439584943330340,-5272932955240744838097600845056573768⟩ := by decide +kernel

theorem row083 : row 83 = some (R 83) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk083_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 83 0 12 12 chunk083_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
