import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk090_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 90 0 12 = some ⟨-107233936839141719015403007828114411483,-60683788107686275166177107170000353331⟩ := by decide +kernel
theorem chunk090_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 90 12 12 = some ⟨-29240100682607724637746555617302472028,-14285512745167921084675907046850880269⟩ := by decide +kernel

theorem row090 : row 90 = some (R 90) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk090_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 90 0 12 12 chunk090_00 h01
  exact h00
theorem chunk091_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 91 0 12 = some ⟨-111708424334645149809828351388229882555,-63807712640961530183550895766939405843⟩ := by decide +kernel
theorem chunk091_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 91 12 12 = some ⟨-31263994254611090886591490757850221794,-15606906480792750591459719657902537682⟩ := by decide +kernel

theorem row091 : row 91 = some (R 91) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk091_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 91 0 12 12 chunk091_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
