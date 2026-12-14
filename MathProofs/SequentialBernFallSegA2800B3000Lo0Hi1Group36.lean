import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk072_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 72 0 12 = some ⟨-28874312801587996807428916510766865849,-6930751638385525862187965180213205277⟩ := by decide +kernel
theorem chunk072_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 72 12 12 = some ⟨-120188154731583899524452620804447754595,-45414162265778393209746704772699313181⟩ := by decide +kernel
theorem chunk072_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 72 24 12 = some ⟨-179634300543163392175629530551812280450,-82296628822091830526453728896359982456⟩ := by decide +kernel

theorem row072 : row 72 = some (R 72) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk072_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 72 12 12 12 chunk072_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 72 0 12 24 chunk072_00 h01
  exact h00
theorem chunk073_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 73 0 12 = some ⟨-28701937869413596459790939334275957599,-6908858798409161410813868631601616623⟩ := by decide +kernel
theorem chunk073_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 73 12 12 = some ⟨-119686108397822841622051005832111612880,-45273113299925709519865279081307693331⟩ := by decide +kernel
theorem chunk073_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 73 24 12 = some ⟨-180573482835719227134184229653561053630,-82621818122613350422020898090276776573⟩ := by decide +kernel

theorem row073 : row 73 = some (R 73) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk073_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 73 12 12 12 chunk073_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 73 0 12 24 chunk073_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
