import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 36 0 12 = some ⟨-67331000271904038430659422114027044823,47077730674653832250057155087098441⟩ := by decide +kernel
theorem chunk036_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 36 12 12 = some ⟨-186770064246058298891693824284161936156,-33639740213014616576205937597447722595⟩ := by decide +kernel
theorem chunk036_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 36 24 12 = some ⟨-144695651461248697261766457867488810930,-54316644092264484686921827021004569410⟩ := by decide +kernel
theorem chunk036_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 36 36 12 = some ⟨-61176037323442734521144043621677078983,-32273147442576902444043392625362061626⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk036_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 36 24 12 12 chunk036_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 36 12 12 24 chunk036_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 36 0 12 36 chunk036_00 h01
  exact h00
theorem chunk037_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 37 0 12 = some ⟨-64915486493906572158703629341229918115,5389516550007793598338446858571124603⟩ := by decide +kernel
theorem chunk037_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 37 12 12 = some ⟨-177368973900083565745064224225726663311,-22695270343380551808167418382166238126⟩ := by decide +kernel
theorem chunk037_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 37 24 12 = some ⟨-141511484605069428669530916096007604092,-50469229269851858829518287661690436134⟩ := by decide +kernel
theorem chunk037_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 37 36 12 = some ⟨-63060128452551415273475124735243651675,-33029473346040728927173740101364295417⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk037_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 37 24 12 12 chunk037_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 37 12 12 24 chunk037_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 37 0 12 36 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
