import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 12 0 12 = some ⟨298190983677253506251304337862655678,865273284742485083235959523336698985⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 12 12 12 = some ⟨1967391313709242720350313577757974593,4307138539019895144326143970884081565⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 12 24 12 = some ⟨3215748116403171025619294053134351121,7339234940283698671665332859394905743⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 12 36 12 = some ⟨2891118080913510410840698262296957740,7372758833399646024952604609896803673⟩ := by decide +kernel
theorem chunk012_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 12 48 12 = some ⟨1802734075940517762939001629699392442,5178036234217434562105882506692756825⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk012_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 12 36 12 12 chunk012_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 12 24 12 24 chunk012_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 12 12 12 36 chunk012_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 12 0 12 48 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 13 0 12 = some ⟨327238307862683369437295611177781069,1031715067509129615740050579958057036⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 13 12 12 = some ⟨2161323158298488857084337067007560178,4991628735679736882284949361139559880⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 13 24 12 = some ⟨3379267681026174274070148068613372328,8273604362077228840973355059405621317⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 13 36 12 = some ⟨2854782668384788905848525985503612228,8027777871767804010632831834547184721⟩ := by decide +kernel
theorem chunk013_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 13 48 12 = some ⟨1678701151089580900828470322410607499,5464322681502428689456504725363692566⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk013_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 13 36 12 12 chunk013_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 13 24 12 24 chunk013_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 13 12 12 36 chunk013_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 13 0 12 48 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
