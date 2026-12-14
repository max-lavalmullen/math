import MathProofs.SequentialBernFallSegA2700B2800Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk052_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 52 0 12 = some ⟨-43799522607724763379031791974122200872,-14355940021332543625056480559517487137⟩ := by decide +kernel
theorem chunk052_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 52 12 12 = some ⟨-5205842475546211997856831094688663350,3854495177622865740680376624141183867⟩ := by decide +kernel

theorem row052 : row 52 = some (R 52) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk052_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 52 0 12 12 chunk052_00 h01
  exact h00
theorem chunk053_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 53 0 12 = some ⟨-49294609883813266065857938612227586475,-18263805027391573645144067627826639927⟩ := by decide +kernel
theorem chunk053_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 53 12 12 = some ⟨-7184781120349952317403213006962976689,2153527095313501005388252264882414047⟩ := by decide +kernel

theorem row053 : row 53 = some (R 53) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk053_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 53 0 12 12 chunk053_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
