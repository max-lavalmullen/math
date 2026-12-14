import MathProofs.SequentialRiseSegA1425B1700Lo4Hi8Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiseSegA1425B1700Lo4Hi8
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 2 0 12 = some ⟨-33853290766002589938711362196459661,5627327423511477386111410620430662⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk002_00
  exact h00
theorem chunk003_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 8 8 12 3 0 12 = some ⟨-18552063207033011985196982734381036,383601176513221792769443697881036⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h00 := chunk003_00
  exact h00

end MathProofs.SequentialRobustLearning.RiseSegA1425B1700Lo4Hi8
