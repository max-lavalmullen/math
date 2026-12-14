import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk052_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 52 0 12 = some ⟨21969773256450345220231373031891077433,43707901536272398277830404692888465466⟩ := by decide +kernel
theorem chunk052_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 52 12 12 = some ⟨15614170116827389449225518251592419116,28121778555151898108686384036865081676⟩ := by decide +kernel

theorem row052 : row 52 = some (R 52) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk052_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 52 0 12 12 chunk052_00 h01
  exact h00
theorem chunk053_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 53 0 12 = some ⟨20564799421352071349327903287306688287,42111680249907143553451073997332418020⟩ := by decide +kernel
theorem chunk053_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 53 12 12 = some ⟨15199917776468188099325968888555233166,27385859199832830267528216923737563266⟩ := by decide +kernel

theorem row053 : row 53 = some (R 53) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk053_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 53 0 12 12 chunk053_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
