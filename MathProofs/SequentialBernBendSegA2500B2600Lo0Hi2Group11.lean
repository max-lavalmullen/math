import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 0 12 = some ⟨-1507280982376087197941089118814209509,2142264558461564883351313081183625177⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 12 12 = some ⟨-6265577798812451631140370570166476706,6336301119892025670474456725161097180⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 24 12 = some ⟨-12496949498899145399941634777933050646,5309556737572349715834311287901697083⟩ := by decide +kernel
theorem chunk022_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 36 12 = some ⟨-12693942883374100885412574628445656532,2256979473857464068047016855758151961⟩ := by decide +kernel
theorem chunk022_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 48 12 = some ⟨-6895450210370893313100012978344984756,1171913343022452464750194871652891209⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk022_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 36 12 12 chunk022_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 24 12 24 chunk022_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 12 12 36 chunk022_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 22 0 12 48 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 0 12 = some ⟨-2109914596893496405265015325058177306,2119509483047767955656332301249866857⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 12 12 = some ⟨-9153365934392643170085703755168049775,5384091165302129778811605943559553243⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 24 12 = some ⟨-16953834090980245188642509646154027984,3193126058876980342636748443919638089⟩ := by decide +kernel
theorem chunk023_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 36 12 = some ⟨-16106599299897268937813620793740897793,211897334019786233902290594371529878⟩ := by decide +kernel
theorem chunk023_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 48 12 = some ⟨-8412564070500867877687369764267581104,148018857999612239086952786838522529⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk023_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 36 12 12 chunk023_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 24 12 24 chunk023_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 12 12 36 chunk023_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 23 0 12 48 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
