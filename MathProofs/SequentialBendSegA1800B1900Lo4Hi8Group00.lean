import MathProofs.SequentialBendSegA1800B1900Lo4Hi8Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BendSegA1800B1900Lo4Hi8
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 0 0 12 = some ⟨-20496193500260422983138946074996620,41622194963233306297869048465447868⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk000_00
  exact h00
theorem chunk001_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 1 0 12 = some ⟨-70200821292475949704925802940034107,117553801988331187659703662179521678⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk001_00
  exact h00

end MathProofs.SequentialRobustLearning.BendSegA1800B1900Lo4Hi8
