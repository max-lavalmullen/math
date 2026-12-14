import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 32 0 12 = some ⟨-57973095037862202672312962042884317608,52786822285492520924086540778444880291⟩ := by decide +kernel
theorem chunk032_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 32 12 12 = some ⟨-135091756833937387218748714086323527490,84841442712394478115207336594761085702⟩ := by decide +kernel
theorem chunk032_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 32 24 12 = some ⟨-140079714869255495717087369094702581082,-18862568701759122056849924509383601122⟩ := by decide +kernel
theorem chunk032_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 32 36 12 = some ⟨-85420930870226944524299492261905701400,-35218992241022132530702021262361792436⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk032_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 32 24 12 12 chunk032_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 32 12 12 24 chunk032_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 32 0 12 36 chunk032_00 h01
  exact h00
theorem chunk033_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 33 0 12 = some ⟨-50239102187988546837972796690612063660,68957984397278031795773436585198157748⟩ := by decide +kernel
theorem chunk033_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 33 12 12 = some ⟨-101411427674487145894405485548624342528,130066244318970031050890913796039879008⟩ := by decide +kernel
theorem chunk033_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 33 24 12 = some ⟨-121275702209382128690056009945016551441,2304779475818599208487445884111458906⟩ := by decide +kernel
theorem chunk033_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 33 36 12 = some ⟨-87157290825137452742360268336037412366,-33782049415348957386132704326607499441⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk033_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 33 24 12 12 chunk033_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 33 12 12 24 chunk033_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 33 0 12 36 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
