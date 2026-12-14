import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk040_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 40 0 12 = some ⟨-28038971486801337216537605713711243213,-5378777533190299632083259541837584184⟩ := by decide +kernel
theorem chunk040_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 40 12 12 = some ⟨-112396661206691471572511978548447063806,-37933000924347797614947228154337821361⟩ := by decide +kernel
theorem chunk040_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 40 24 12 = some ⟨-128856923653874596946319552672206237629,-57091603166663017390760606937743594411⟩ := by decide +kernel
theorem chunk040_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 40 36 12 = some ⟨-78226586276961817030129479684722386610,-42113867376049868509587807255696921034⟩ := by decide +kernel
theorem chunk040_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 40 48 12 = some ⟨-32000556841324053525918244978036358778,-16767328383214093812818736091564699769⟩ := by decide +kernel

theorem row040 : row 40 = some (R 40) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk040_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 40 36 12 12 chunk040_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 40 24 12 24 chunk040_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 40 12 12 36 chunk040_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 40 0 12 48 chunk040_00 h01
  exact h00
theorem chunk041_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 41 0 12 = some ⟨-29820150952956179892389928210293950062,-5882716428478560242233861709814246152⟩ := by decide +kernel
theorem chunk041_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 41 12 12 = some ⟨-118561264966059981298844346131548470818,-40053655284829498755292795076986761777⟩ := by decide +kernel
theorem chunk041_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 41 24 12 = some ⟨-134185663379952854404588911908241202901,-59423463344422829160292882029217551947⟩ := by decide +kernel
theorem chunk041_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 41 36 12 = some ⟨-80970309431269284787777037690546479795,-43951815223919211419074856394959109430⟩ := by decide +kernel
theorem chunk041_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 41 48 12 = some ⟨-33152676352179593421277348474454911909,-17773105505882689865906799053205065609⟩ := by decide +kernel

theorem row041 : row 41 = some (R 41) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk041_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 41 36 12 12 chunk041_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 41 24 12 24 chunk041_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 41 12 12 36 chunk041_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 41 0 12 48 chunk041_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
