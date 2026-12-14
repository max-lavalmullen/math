import MathProofs.SequentialBernFallSegA2800B3000Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk106_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 106 0 12 = some ⟨-170219471462510689185686927361649436899,-80863652673289615482242270397341962003⟩ := by decide +kernel
theorem chunk106_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 106 12 12 = some ⟨-74647832113815136210640983806149462762,-34436354050000516219948422340282856209⟩ := by decide +kernel

theorem row106 : row 106 = some (R 106) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk106_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 106 0 12 12 chunk106_00 h01
  exact h00
theorem chunk107_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 107 0 12 = some ⟨-172654181287741294445009586157214022984,-81518280406732681035265710277523238769⟩ := by decide +kernel
theorem chunk107_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 107 12 12 = some ⟨-76864565730015568719565435672648158131,-35335071451167881249684389814770906920⟩ := by decide +kernel

theorem row107 : row 107 = some (R 107) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk107_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 107 0 12 12 chunk107_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo1Hi2
