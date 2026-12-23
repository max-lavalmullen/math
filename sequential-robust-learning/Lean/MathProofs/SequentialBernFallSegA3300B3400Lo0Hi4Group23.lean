import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk046_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 0 12 = some ⟨-32413036540305867781873926692955335610,-11035877791549808751752758914444185420⟩ := by decide +kernel
theorem chunk046_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 12 12 = some ⟨-100526627484857666869867321617374402733,-43787115275685048599103343896072459255⟩ := by decide +kernel
theorem chunk046_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 24 12 = some ⟨-76377694635354188324062025079198426208,-30755256372836647606881759806854454327⟩ := by decide +kernel
theorem chunk046_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 36 12 = some ⟨-15178746427310860577120032037136936802,-5285428722309732173179502024142081392⟩ := by decide +kernel
theorem chunk046_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 48 12 = some ⟨-777929608548783678206447069191148133,-175968901672806641476774971601263338⟩ := by decide +kernel
theorem chunk046_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 60 12 = some ⟨6907086762392788359291605372288497,41081366245207429519496401298622509⟩ := by decide +kernel

theorem row046 : row 46 = some (R 46) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk046_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 48 12 12 chunk046_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 36 12 24 chunk046_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 24 12 36 chunk046_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 12 12 48 chunk046_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 46 0 12 60 chunk046_00 h01
  exact h00
theorem chunk047_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 0 12 = some ⟨-29494337385267122554512370961233749985,-10024652369812471268517999876391574208⟩ := by decide +kernel
theorem chunk047_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 12 12 = some ⟨-95780746276239594618321124694661552950,-41216582550650223894879325506398983660⟩ := by decide +kernel
theorem chunk047_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 24 12 = some ⟨-76744260992646876624865238216118730632,-30341372134056599754883282353000879010⟩ := by decide +kernel
theorem chunk047_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 36 12 = some ⟨-15752584844317990291167622066227224396,-5404735240750937653492070565412872837⟩ := by decide +kernel
theorem chunk047_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 48 12 = some ⟨-861743477555621808439477164753360827,-215513119473616347639101206778888175⟩ := by decide +kernel
theorem chunk047_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 60 12 = some ⟨2603753663382557094630151395266006,31609865096837780366663094087436960⟩ := by decide +kernel

theorem row047 : row 47 = some (R 47) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk047_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 48 12 12 chunk047_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 36 12 24 chunk047_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 24 12 36 chunk047_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 12 12 48 chunk047_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 47 0 12 60 chunk047_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
