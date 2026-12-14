import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk052_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 0 12 = some ⟨-37853873337571936723538769850417396761,-2463697165616996353925188489581594754⟩ := by decide +kernel
theorem chunk052_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 12 12 = some ⟨-135664708788938035240140677535856987710,-28760915513237735407411035958433797818⟩ := by decide +kernel
theorem chunk052_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 24 12 = some ⟨-144399462808044778452134224339662243142,-51832842058189945111585163821417461349⟩ := by decide +kernel
theorem chunk052_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 36 12 = some ⟨-96938648375517000087083399606601693473,-50390751984234592100354877113226282596⟩ := by decide +kernel
theorem chunk052_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 48 12 = some ⟨-44710469654617387238404942798296954543,-28367003449747304458096718012817474880⟩ := by decide +kernel

theorem row052 : row 52 = some (R 52) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk052_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 36 12 12 chunk052_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 24 12 24 chunk052_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 12 12 36 chunk052_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 52 0 12 48 chunk052_00 h01
  exact h00
theorem chunk053_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 0 12 = some ⟨-37114900527727346951662129779025037154,-554416767525274538669568086330971967⟩ := by decide +kernel
theorem chunk053_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 12 12 = some ⟨-131263040346736828763702331386089894289,-22504447355544662985877928461570905104⟩ := by decide +kernel
theorem chunk053_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 24 12 = some ⟨-139962194790036301115479004405554974188,-47094019149091868694638198352794537984⟩ := by decide +kernel
theorem chunk053_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 36 12 = some ⟨-96623054274433813546516723713002678364,-49365174014211289428052812013708530778⟩ := by decide +kernel
theorem chunk053_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 48 12 = some ⟨-45801444773780377714618901978753445546,-28990346756706701429077235728502402654⟩ := by decide +kernel

theorem row053 : row 53 = some (R 53) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk053_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 36 12 12 chunk053_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 24 12 24 chunk053_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 12 12 36 chunk053_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 53 0 12 48 chunk053_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
