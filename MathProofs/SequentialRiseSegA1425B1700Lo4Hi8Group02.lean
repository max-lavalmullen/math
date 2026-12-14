import MathProofs.SequentialRiseSegA1425B1700Lo4Hi8Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiseSegA1425B1700Lo4Hi8
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 4 0 12 = some ⟨-9634123066019537726709342574852251,-1110287090999272923990298658194⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk004_00
  exact h00
theorem chunk005_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 5 0 12 = some ⟨-5289611967110289296215358955567556,-1585436787345378659056213975974⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk005_00
  exact h00

end MathProofs.SequentialRobustLearning.RiseSegA1425B1700Lo4Hi8
