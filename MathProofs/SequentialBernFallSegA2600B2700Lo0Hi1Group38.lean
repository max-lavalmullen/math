import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk076_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 76 0 12 = some ⟨-18498137084252930807383164444126883326,-6127488504605653424421423489193952097⟩ := by decide +kernel
theorem chunk076_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 76 12 12 = some ⟨-91551326736005098715112402201006868749,-44004376791699269935895325450838371731⟩ := by decide +kernel
theorem chunk076_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 76 24 12 = some ⟨-168987095536439456043624065692192227569,-95321590625454910947545151984426649376⟩ := by decide +kernel
theorem chunk076_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 76 36 12 = some ⟨-209716640492564740181504632198034810524,-126986619880114385319178078766068495596⟩ := by decide +kernel

theorem row076 : row 76 = some (R 76) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk076_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 76 24 12 12 chunk076_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 76 12 12 24 chunk076_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 76 0 12 36 chunk076_00 h01
  exact h00
theorem chunk077_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 77 0 12 = some ⟨-18547981817428289013201839228471138909,-6186660133563151597617321539447539009⟩ := by decide +kernel
theorem chunk077_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 77 12 12 = some ⟨-91472865025257640635537223444759246294,-44201218014502764622736953956831644136⟩ := by decide +kernel
theorem chunk077_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 77 24 12 = some ⟨-169676444322862209526380687276884398800,-95907033348626496052437384157133574807⟩ := by decide +kernel
theorem chunk077_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 77 36 12 = some ⟨-212450127213220962233720587157849580924,-128721001265422251267598992825450395594⟩ := by decide +kernel

theorem row077 : row 77 = some (R 77) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk077_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 77 24 12 12 chunk077_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 77 12 12 24 chunk077_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 77 0 12 36 chunk077_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
