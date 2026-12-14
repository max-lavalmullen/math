import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk042_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 42 0 12 = some ⟨-22029013050298259365811973969476860178,-4691278098020875866841294790438004025⟩ := by decide +kernel
theorem chunk042_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 42 12 12 = some ⟨-92334867697664471774480342392675424630,-35744375168149149184791903899420283732⟩ := by decide +kernel
theorem chunk042_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 42 24 12 = some ⟨-129023062914164028801172274378361009243,-62414555158556279512829839408524072154⟩ := by decide +kernel

theorem row042 : row 42 = some (R 42) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk042_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 42 12 12 12 chunk042_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 42 0 12 24 chunk042_00 h01
  exact h00
theorem chunk043_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 43 0 12 = some ⟨-23442232206582833057885442001956524236,-5433084626726026707406455744643369920⟩ := by decide +kernel
theorem chunk043_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 43 12 12 = some ⟨-98378452072978063854594543731425127048,-39759552218139507043710997103303418559⟩ := by decide +kernel
theorem chunk043_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 43 24 12 = some ⟨-138122774095956408083697354763867097978,-68818648060136620531584063178438076721⟩ := by decide +kernel

theorem row043 : row 43 = some (R 43) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk043_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 43 12 12 12 chunk043_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 43 0 12 24 chunk043_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
