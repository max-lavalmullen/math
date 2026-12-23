import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk086_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 86 0 12 = some ⟨-293533077076605646479019206339034088518,-211781268982345231898894949234054438691⟩ := by decide +kernel
theorem chunk086_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 86 12 12 = some ⟨-369979266934059108691719028525478576689,-287995456120604898951611238989365476427⟩ := by decide +kernel
theorem chunk086_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 86 24 12 = some ⟨-382687406689973264504686991671696916068,-306494458061964799527977351083049085382⟩ := by decide +kernel
theorem chunk086_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 86 36 12 = some ⟨-329567015312330792017384913440248956019,-271561643966484313815211234120102014335⟩ := by decide +kernel

theorem row086 : row 86 = some (R 86) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk086_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 86 24 12 12 chunk086_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 86 12 12 24 chunk086_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 86 0 12 36 chunk086_00 h01
  exact h00
theorem chunk087_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 87 0 12 = some ⟨-287800164511472370069258034149282355499,-210339109088420363802195645136306980524⟩ := by decide +kernel
theorem chunk087_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 87 12 12 = some ⟨-373352112560382489422953322655480532997,-284796700693354189666232137950276605636⟩ := by decide +kernel
theorem chunk087_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 87 24 12 = some ⟨-385501851384189195277405049703521559882,-307090599720781115633710868126317096896⟩ := by decide +kernel
theorem chunk087_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 87 36 12 = some ⟨-333863903687545439473274218633514321477,-274431539753554637680677406285817750151⟩ := by decide +kernel

theorem row087 : row 87 = some (R 87) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk087_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 87 24 12 12 chunk087_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 87 12 12 24 chunk087_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 87 0 12 36 chunk087_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
