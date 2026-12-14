import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 30 0 12 = some ⟨-60504117329356986305694208791591324545,-9667158525360664131047346092711545189⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 30 12 12 = some ⟨-183275899452649608624229468281055698634,-53312684171207126432298064290639808160⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 30 24 12 = some ⟨-134771927504041385569680807611216601585,-56950626252975177837182617328503135162⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 30 36 12 = some ⟨-48947805992355023323076988092591912132,-23939702747243277948059282858204786345⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk030_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 30 24 12 12 chunk030_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 30 12 12 24 chunk030_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 30 0 12 36 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 31 0 12 = some ⟨-63556182034171444627854715830240109910,-10218483662829549032052556317764223139⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 31 12 12 = some ⟨-189482760803008948354683891796947195341,-54527230160388147250071862251139240787⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 31 24 12 = some ⟨-138864021659911584092510152918459339981,-58696517107257487271828885238040504460⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 31 36 12 = some ⟨-50872185496054001151734101938625814782,-25646637249963586112316068541487410979⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk031_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 31 24 12 12 chunk031_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 31 12 12 24 chunk031_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 31 0 12 36 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
