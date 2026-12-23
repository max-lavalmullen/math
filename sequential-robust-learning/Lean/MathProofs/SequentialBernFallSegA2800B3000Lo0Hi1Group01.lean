import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 2 0 12 = some ⟨112819461910974148023155787813148,19307429849748678711310621120752209⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 2 12 12 = some ⟨8565240131043924550612739288826743,103844389358689438399552193133948754⟩ := by decide +kernel
theorem chunk002_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 2 24 12 = some ⟨22109600841568568793540693974715563,218587009546803737031805161398763859⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk002_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 2 12 12 12 chunk002_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 2 0 12 24 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 3 0 12 = some ⟨4104882068246493049840742817152225,41922828443745617611387085712922089⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 3 12 12 = some ⟨39567938756764481486483619264504115,232205838225847467172302034938446672⟩ := by decide +kernel
theorem chunk003_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 3 24 12 = some ⟨93310431369649329782472328739383814,489235045704169436078402414221561472⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk003_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 3 12 12 12 chunk003_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 3 0 12 24 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
