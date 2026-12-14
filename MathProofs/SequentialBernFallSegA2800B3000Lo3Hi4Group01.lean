import MathProofs.SequentialBernFallSegA2800B3000Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 2 0 12 = some ⟨11523457154278735285724125972182055,272592177974982506798885153033496960⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk002_00
  exact h00
theorem chunk003_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 3 0 12 = some ⟨33039145271878732781807310922799664,469101273600058166892054405786086450⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk003_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
