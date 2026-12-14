import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 38 0 12 = some ⟨-24365562575282130219087098435905001526,-4177531895941420367724716518218290751⟩ := by decide +kernel
theorem chunk038_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 38 12 12 = some ⟨-98953869386312421483771913450276494649,-32499599549506732054508387808989802686⟩ := by decide +kernel
theorem chunk038_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 38 24 12 = some ⟨-116669272837928781011923247498451844744,-50926926512660590000528405105876681972⟩ := by decide +kernel
theorem chunk038_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 38 36 12 = some ⟨-72158452717963353852344812343837611007,-37685070380834945091109479024533946170⟩ := by decide +kernel
theorem chunk038_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 38 48 12 = some ⟨-29633927645908451744941360656244749894,-14674696699708751402271786557593843609⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk038_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 38 36 12 12 chunk038_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 38 24 12 24 chunk038_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 38 12 12 36 chunk038_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 38 0 12 48 chunk038_00 h01
  exact h00
theorem chunk039_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 39 0 12 = some ⟨-26102441055789209313970605119398366348,-4807567639552170067693597408091427653⟩ := by decide +kernel
theorem chunk039_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 39 12 12 = some ⟨-105830417442430515495658925976904304814,-35328973802195340094291653477286709178⟩ := by decide +kernel
theorem chunk039_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 39 24 12 = some ⟨-122969702833242839467658025049780552775,-54024020104890366252466730723304865400⟩ := by decide +kernel
theorem chunk039_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 39 36 12 = some ⟨-75393094711937988033002729493422604205,-39869965780683924279703666718194424959⟩ := by decide +kernel
theorem chunk039_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 39 48 12 = some ⟨-30826914474817003305616741206071961514,-15694030788389260995665538828655043700⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk039_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 39 36 12 12 chunk039_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 39 24 12 24 chunk039_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 39 12 12 36 chunk039_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 39 0 12 48 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
