import MathProofs.SequentialBernFallSegA2700B2800Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 14 0 12 = some ⟨10361930967915125238242623439304835263,20840531839675804663240183550732981873⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 14 12 12 = some ⟨7730714247340380172603576416720934749,16542688973512896407776491288536951612⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk014_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 14 0 12 12 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 15 0 12 = some ⟨11967828825603810178389208620248407150,23914453038349757270707781576166244523⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 15 12 12 = some ⟨8800908161869197972539240083628303113,18479272560515048720065706648131962418⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk015_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 15 0 12 12 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
