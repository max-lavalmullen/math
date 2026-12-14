import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk048_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 48 0 12 = some ⟨-28439201870126170105634864732524282794,-8291639946510791850223921216912371653⟩ := by decide +kernel
theorem chunk048_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 48 12 12 = some ⟨-120642525986556239559990143265303711809,-54809663254631165832959094365193679300⟩ := by decide +kernel
theorem chunk048_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 48 24 12 = some ⟨-176140871849763695999623727642069805034,-94382083795195004921400989908008563258⟩ := by decide +kernel

theorem row048 : row 48 = some (R 48) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk048_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 48 12 12 12 chunk048_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 48 0 12 24 chunk048_00 h01
  exact h00
theorem chunk049_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 49 0 12 = some ⟨-28956332794667113389493549834802798931,-8605845111458192533088859359636226068⟩ := by decide +kernel
theorem chunk049_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 49 12 12 = some ⟨-123153409114676942359614511971510909959,-56670728763004038939344907722998963859⟩ := by decide +kernel
theorem chunk049_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 49 24 12 = some ⟨-181920243755734207801773440904108190284,-98091153506700613721807460075454333772⟩ := by decide +kernel

theorem row049 : row 49 = some (R 49) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk049_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 49 12 12 12 chunk049_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 49 0 12 24 chunk049_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
