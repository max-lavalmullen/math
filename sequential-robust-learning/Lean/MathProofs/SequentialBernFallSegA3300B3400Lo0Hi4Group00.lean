import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 0 12 = some ⟨-5173429147830479733226858645427086,17201373443850429485139902441461529⟩ := by decide +kernel
theorem chunk000_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 12 12 = some ⟨-22274311996838644095908859854945662,71738647538238420561364418720226306⟩ := by decide +kernel
theorem chunk000_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 24 12 = some ⟨-26231530504799920500429016534342439,84365011430823116472130872317672417⟩ := by decide +kernel
theorem chunk000_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 36 12 = some ⟨-14744514792869540530663237396369854,47550633723708484364035827057170188⟩ := by decide +kernel
theorem chunk000_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 48 12 = some ⟨-4635460969318996365956873489401825,14912957705722193080491779040597551⟩ := by decide +kernel
theorem chunk000_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 60 12 = some ⟨-849917797689856265266949082486672,2759139649016792375347355831674201⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk000_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 48 12 12 chunk000_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 36 12 24 chunk000_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 24 12 36 chunk000_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 12 12 48 chunk000_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 0 0 12 60 chunk000_00 h01
  exact h00
theorem chunk001_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 0 12 = some ⟨273728767853537828714919876051181,114457118534598535216826485043401984⟩ := by decide +kernel
theorem chunk001_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 12 12 = some ⟨12806811403338222262621021168649591,477600730973879313788238725336341646⟩ := by decide +kernel
theorem chunk001_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 24 12 = some ⟨16061835295126527264314925419498952,561039620777170456476015279465629986⟩ := by decide +kernel
theorem chunk001_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 36 12 = some ⟨8365604914902331052611125417556007,314236498221327775566025355808277765⟩ := by decide +kernel
theorem chunk001_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 48 12 = some ⟨2207359975135946210979847096626847,97690115639413150008407916342385950⟩ := by decide +kernel
theorem chunk001_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 60 12 = some ⟨357607410481568336856234884642405,17870883079793577917386407339496570⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk001_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 48 12 12 chunk001_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 36 12 24 chunk001_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 24 12 36 chunk001_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 12 12 48 chunk001_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 1 0 12 60 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
