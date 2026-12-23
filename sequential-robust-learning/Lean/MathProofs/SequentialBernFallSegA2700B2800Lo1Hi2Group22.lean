import MathProofs.SequentialBernFallSegA2700B2800Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 44 0 12 = some ⟨-5286606817664438753865167295314939010,16420267376002490952934093854820930231⟩ := by decide +kernel
theorem chunk044_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 44 12 12 = some ⟨7111639432376180022271842052769205133,17352945070943729809369178021116002773⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk044_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 44 0 12 12 chunk044_00 h01
  exact h00
theorem chunk045_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 45 0 12 = some ⟨-9598703473786054141793251597679415668,12696601927395435646229075719045335192⟩ := by decide +kernel
theorem chunk045_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 45 12 12 = some ⟨5896426785152986192697881953088239501,15780928097538870982708357732513164348⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk045_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 45 0 12 12 chunk045_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
