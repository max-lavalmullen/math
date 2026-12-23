import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk050_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 50 0 12 = some ⟨-34091873387232002489305611018458467779,-9813509647551499856002481856556577817⟩ := by decide +kernel
theorem chunk050_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 50 12 12 = some ⟨-99513303966731500416366439164741558213,-48625212684753905529992084745683109590⟩ := by decide +kernel
theorem chunk050_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 50 24 12 = some ⟨-80845021509396575730512383393850089312,-44497685360653374548891135613719700980⟩ := by decide +kernel
theorem chunk050_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 50 36 12 = some ⟨-28590031582503190916678066158744128076,-14347436724177718868657647551139517062⟩ := by decide +kernel

theorem row050 : row 50 = some (R 50) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk050_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 50 24 12 12 chunk050_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 50 12 12 24 chunk050_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 50 0 12 36 chunk050_00 h01
  exact h00
theorem chunk051_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 51 0 12 = some ⟨-34922435681222356449284911917674516791,-10382993225493008911298036607386291939⟩ := by decide +kernel
theorem chunk051_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 51 12 12 = some ⟨-102431041674300559743613291903338635636,-50801437828872182530800299597622944336⟩ := by decide +kernel
theorem chunk051_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 51 24 12 = some ⟨-84658044666009388320860368986708469043,-46869088280890708079621507616530237657⟩ := by decide +kernel
theorem chunk051_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 51 36 12 = some ⟨-30906225702844376330243824113448891532,-15822070200318310675023670910970057460⟩ := by decide +kernel

theorem row051 : row 51 = some (R 51) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk051_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 51 24 12 12 chunk051_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 51 12 12 24 chunk051_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 51 0 12 36 chunk051_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
