import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 32 0 12 = some ⟨-5179767616157558378402278586385052284,3325446412184097158117173150179303286⟩ := by decide +kernel
theorem chunk032_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 32 12 12 = some ⟨-19992734012766910773882945041090200376,8522568661857063544535921673914267791⟩ := by decide +kernel
theorem chunk032_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 32 24 12 = some ⟨-28537705682530913330898424524399096767,6689889148300497355007585969479582976⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk032_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 32 12 12 12 chunk032_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 32 0 12 24 chunk032_00 h01
  exact h00
theorem chunk033_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 33 0 12 = some ⟨-6674549927088593309860857011038507936,2562667226607427775462278748467862367⟩ := by decide +kernel
theorem chunk033_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 33 12 12 = some ⟨-26770775290906839902484889705872881447,3922887874104211619840507685057067672⟩ := by decide +kernel
theorem chunk033_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 33 24 12 = some ⟨-37933099027769277521138710877253209510,-498955184861870456848550284705402748⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk033_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 33 12 12 12 chunk033_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 33 0 12 24 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
