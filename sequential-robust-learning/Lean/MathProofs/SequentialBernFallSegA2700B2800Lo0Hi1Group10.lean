import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 20 0 12 = some ⟨2689991161964826584993024309821271027,5777824439353759102000488653557468010⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 20 12 12 = some ⟨15774667043021660686266563360628556851,29344204307119922651921151405109231605⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 20 24 12 = some ⟨26789100809009149941295902059573761870,49876452537613021537116791933024578603⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk020_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 20 12 12 12 chunk020_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 20 0 12 24 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 21 0 12 = some ⟨2802558623223698553265004520618499946,5961103670213063697014295270998484926⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 21 12 12 = some ⟨16065005179438811998813495437773003205,30065218543734503522264881979379944662⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 21 24 12 = some ⟨26546005541687353264496275509106000443,50425686872242589369937874347497787895⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk021_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 21 12 12 12 chunk021_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 21 0 12 24 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
