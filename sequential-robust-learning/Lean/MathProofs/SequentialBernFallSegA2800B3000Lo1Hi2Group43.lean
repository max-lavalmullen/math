import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk086_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 86 0 12 = some ⟨-106045873085997862962600830562187583831,-51459868988275732443147354560204303484⟩ := by decide +kernel
theorem chunk086_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 86 12 12 = some ⟨-33591565470729070024434886926524665020,-14451073815915227304645600191318192805⟩ := by decide +kernel

theorem row086 : row 86 = some (R 86) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk086_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 86 0 12 12 chunk086_00 h01
  exact h00
theorem chunk087_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 87 0 12 = some ⟨-109933166999201517112956960514218037022,-53648210470155761885993035323556458172⟩ := by decide +kernel
theorem chunk087_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 87 12 12 = some ⟨-35536498153391691086793559258583242446,-15577678357957724348836355259826244482⟩ := by decide +kernel

theorem row087 : row 87 = some (R 87) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk087_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 87 0 12 12 chunk087_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
