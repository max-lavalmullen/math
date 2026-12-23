import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk068_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 68 0 12 = some ⟨-28755105341949377211813477771491794331,-6675350874052488990173693304110829025⟩ := by decide +kernel
theorem chunk068_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 68 12 12 = some ⟨-118592015867773982371627674203928609462,-44514027266931029520252301900049895697⟩ := by decide +kernel
theorem chunk068_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 68 24 12 = some ⟨-171023511457078630996976506093058607206,-79069698483752150307300071640420037126⟩ := by decide +kernel

theorem row068 : row 68 = some (R 68) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk068_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 68 12 12 12 chunk068_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 68 0 12 24 chunk068_00 h01
  exact h00
theorem chunk069_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 69 0 12 = some ⟨-28942798208039875305521510615805045159,-6767648481939994253800626469211761681⟩ := by decide +kernel
theorem chunk069_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 69 12 12 = some ⟨-119582126019984722968299717823151195390,-44993732938901772470161994442050079592⟩ := by decide +kernel
theorem chunk069_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 69 24 12 = some ⟨-173820915506385543303539187503895756412,-80298046695523624933016991400136025027⟩ := by decide +kernel

theorem row069 : row 69 = some (R 69) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk069_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 69 12 12 12 chunk069_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 69 0 12 24 chunk069_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
