import MathProofs.SequentialBernBendSegA2500B2600Lo4Hi9Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo4Hi9
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 8 12 0 0 12 = some ⟨-4094176373906190962534073712550177,22602014599184542331423698439727440⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk000_00
  exact h00
theorem chunk001_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 4 9 8 12 1 0 12 = some ⟨-3867389405000689934610039595075649,41402497709549632608305273994177813⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk001_00
  exact h00

end MathProofs.SequentialRobustLearning.BernBendSegA2500B2600Lo4Hi9
