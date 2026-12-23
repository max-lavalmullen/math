import MathProofs.SequentialBernFallSegA2700B2800Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 36 0 12 = some ⟨19160230553516749695628062241169787257,41666759146380037533829285046307635006⟩ := by decide +kernel
theorem chunk036_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 36 12 12 = some ⟨14290241669844304363146530878323273551,27558959385367700884875767661636800609⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk036_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 36 0 12 12 chunk036_00 h01
  exact h00
theorem chunk037_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 37 0 12 = some ⟨17127087864979802309572788276842050018,39281128500946474853266391681733567738⟩ := by decide +kernel
theorem chunk037_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 37 12 12 = some ⟨13602504737733619142800925559300813418,26572954441795275612050781022137373444⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk037_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 37 0 12 12 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
