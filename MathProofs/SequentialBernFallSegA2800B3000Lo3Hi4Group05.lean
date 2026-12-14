import MathProofs.SequentialBernFallSegA2800B3000Lo3Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 10 0 12 = some ⟨221323061231435153914586624145360734,1062811448501255842697369011445538231⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk010_00
  exact h00
theorem chunk011_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 3 4 32 12 11 0 12 = some ⟨230056303041758288392455338595797943,1076737551203301961107029346466397241⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h00 := chunk011_00
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo3Hi4
