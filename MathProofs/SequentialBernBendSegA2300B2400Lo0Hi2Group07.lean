import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 14 0 12 = some ⟨-11192739801644414287816730071755892081,4303571422572750128746322139280239925⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 14 12 12 = some ⟨-43004258673257750160416512673552417700,4215250023845572753670737571352756245⟩ := by decide +kernel
theorem chunk014_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 14 24 12 = some ⟨-48299666618291986965625808027839185107,-2236252741409919903189223079084948629⟩ := by decide +kernel
theorem chunk014_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 14 36 12 = some ⟨-23014325421207435674222302180229565939,-1361126954992093116772273581293040480⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk014_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 14 24 12 12 chunk014_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 14 12 12 24 chunk014_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 14 0 12 36 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 15 0 12 = some ⟨-15756481855136264898075330240819917325,3307157630178694528287296476151590494⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 15 12 12 = some ⟨-59112420142443665544246207574975443294,-1714012566923409758004256485214259885⟩ := by decide +kernel
theorem chunk015_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 15 24 12 = some ⟨-61047948496391546335781496761064796568,-8080200390190484367225569916689581914⟩ := by decide +kernel
theorem chunk015_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 15 36 12 = some ⟨-27456349121902477725961339705387860677,-3631536413921530708841633585420057454⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk015_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 15 24 12 12 chunk015_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 15 12 12 24 chunk015_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 15 0 12 36 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
