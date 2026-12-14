import MathProofs.SequentialBernBendSegA2300B2400Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2300B2400Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 20 12 12 0 12 = some ⟨-4402424616614686298893894704820483012,989018244664031038750532036773347076⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk012_00
  exact h00
theorem chunk013_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 20 12 13 0 12 = some ⟨-5073704664809011943343091370550960008,484231903568902991903071169740113846⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk013_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2300B2400Lo2Hi4
