import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk064_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 64 0 12 = some ⟨-27176799749162380938624150680663502458,-5877618851312725890520908808199505096⟩ := by decide +kernel
theorem chunk064_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 64 12 12 = some ⟨-111625057812636474392706240328169965479,-40622844813935553792569851387749476706⟩ := by decide +kernel
theorem chunk064_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 64 24 12 = some ⟨-156543769845390177890609114464533149668,-71536919611563271222971895339361492098⟩ := by decide +kernel

theorem row064 : row 64 = some (R 64) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk064_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 64 12 12 12 chunk064_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 64 0 12 24 chunk064_00 h01
  exact h00
theorem chunk065_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 65 0 12 = some ⟨-27751113607111314181552105663117269483,-6121529500037024369183764327703050379⟩ := by decide +kernel
theorem chunk065_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 65 12 12 = some ⟨-113890183577046367896667229208288282291,-41915474711817106715906439614371941255⟩ := by decide +kernel
theorem chunk065_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 65 24 12 = some ⟨-160800940646357603350586998276025734452,-73826498714220948528622330360165514803⟩ := by decide +kernel

theorem row065 : row 65 = some (R 65) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk065_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 65 12 12 12 chunk065_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 65 0 12 24 chunk065_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
