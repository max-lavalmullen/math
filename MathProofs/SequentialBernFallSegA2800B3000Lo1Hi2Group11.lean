import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 22 0 12 = some ⟨13409658700988932748119311991270681094,26273138422973124847254486614161349255⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 22 12 12 = some ⟨9615069128292431015481564674434037287,20055472197255227219315351461513144462⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk022_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 22 0 12 12 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 23 0 12 = some ⟨14567022150899600771464050331133418943,28407980258307958767796988185512615694⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 23 12 12 = some ⟨10280252977939472036132591327813075701,21374535905375893816776492024811947570⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk023_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 23 0 12 12 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
