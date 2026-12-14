import MathProofs.SequentialBernFallSegA2700B2800Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk064_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 64 0 12 = some ⟨-112268964431078233270196669052434030104,-61662300902332836407461417774108543103⟩ := by decide +kernel
theorem chunk064_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 64 12 12 = some ⟨-33966278049652731741876111841794794768,-16480119152719399565962282033578395450⟩ := by decide +kernel

theorem row064 : row 64 = some (R 64) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk064_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 64 0 12 12 chunk064_00 h01
  exact h00
theorem chunk065_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 65 0 12 = some ⟨-118093193734722742335736286113776147317,-65468591985308625719520238128547113964⟩ := by decide +kernel
theorem chunk065_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 65 12 12 = some ⟨-36847762032268524024529202880408651559,-18236618800031650520182261587470638167⟩ := by decide +kernel

theorem row065 : row 65 = some (R 65) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk065_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 65 0 12 12 chunk065_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
