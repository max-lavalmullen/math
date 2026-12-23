import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 2 0 12 = some ⟨14371764556345527992514667121477215,70547389164406380228048550114662716⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 2 12 12 = some ⟨81381909134458424542661951574203919,366441803808977574524419966652089067⟩ := by decide +kernel
theorem chunk002_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 2 24 12 = some ⟨129781704727563347354057127797460239,610312381831662343187089037485133840⟩ := by decide +kernel
theorem chunk002_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 2 36 12 = some ⟨112907216287204695340020612701880635,574986776822503990205677513703668386⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk002_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 2 24 12 12 chunk002_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 2 12 12 24 chunk002_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 2 0 12 36 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 3 0 12 = some ⟨45714482028913518385075330193989174,164433188571170734793393543862305173⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 3 12 12 = some ⟨257804900778145565317007978268783843,846199178403041960428659710037894609⟩ := by decide +kernel
theorem chunk003_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 3 24 12 = some ⟨401302036894014707117289204763391511,1386641833045620649116132155491903368⟩ := by decide +kernel
theorem chunk003_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 3 36 12 = some ⟨337637552153069457692821403148604241,1275059020291875721963777432977015555⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk003_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 3 24 12 12 chunk003_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 3 12 12 24 chunk003_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 3 0 12 36 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
