import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk102_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 102 0 12 = some ⟨-160158698356104145719217383284720755786,-77372187823769078465808074339801682806⟩ := by decide +kernel
theorem chunk102_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 102 12 12 = some ⟨-66111096806853417440530099673226670733,-30879615034467093636424065883878829215⟩ := by decide +kernel

theorem row102 : row 102 = some (R 102) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk102_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 102 0 12 12 chunk102_00 h01
  exact h00
theorem chunk103_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 103 0 12 = some ⟨-163179159468041798375278007164954047340,-78565522862403453714705428612523557035⟩ := by decide +kernel
theorem chunk103_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 103 12 12 = some ⟨-68513607136081402407752671194150788773,-31863328257722550118039610383087599003⟩ := by decide +kernel

theorem row103 : row 103 = some (R 103) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk103_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 103 0 12 12 chunk103_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
