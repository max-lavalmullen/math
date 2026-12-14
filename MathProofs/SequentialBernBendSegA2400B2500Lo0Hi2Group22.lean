import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 44 0 12 = some ⟨-31068288397171383176725896669869699950,71927301367095008809421810259417199165⟩ := by decide +kernel
theorem chunk044_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 44 12 12 = some ⟨-41653895590720693172322508009047330081,150043455878562531674019194797689668455⟩ := by decide +kernel
theorem chunk044_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 44 24 12 = some ⟨-71008845272893638924885116054968042174,26269590801833627006642482269583218616⟩ := by decide +kernel
theorem chunk044_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 44 36 12 = some ⟨-70212866080534357045243620148194978405,-28404858174363750740137757845250425110⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk044_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 44 24 12 12 chunk044_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 44 12 12 24 chunk044_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 44 0 12 36 chunk044_00 h01
  exact h00
theorem chunk045_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 45 0 12 = some ⟨-24454896776987738471308053929480585580,83281223274711410717621076033169309421⟩ := by decide +kernel
theorem chunk045_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 45 12 12 = some ⟨-15719966577631365857278072738091414240,183751725496440819968712905652781309283⟩ := by decide +kernel
theorem chunk045_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 45 24 12 = some ⟨-53763691040223687835356852327744157007,48183240624782108804619441995488466990⟩ := by decide +kernel
theorem chunk045_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 45 36 12 = some ⟨-69361463972097991427892345208752318282,-25929478130583820155389023116293951562⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk045_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 45 24 12 12 chunk045_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 45 12 12 24 chunk045_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 45 0 12 36 chunk045_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
