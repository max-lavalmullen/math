import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk040_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 0 12 = some ⟨-48505508654007177627962356428618194855,-16058506601414456558272419854503453349⟩ := by decide +kernel
theorem chunk040_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 12 12 = some ⟨-117347970451763351637711483593291078102,-53934346978108338483549545610873762908⟩ := by decide +kernel
theorem chunk040_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 24 12 = some ⟨-66569909007169818632155891581392323019,-29126752654565024988020478546202200250⟩ := by decide +kernel
theorem chunk040_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 36 12 = some ⟨-10349880422234372588571017913218848942,-3633406525870492962676413027013842006⟩ := by decide +kernel
theorem chunk040_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 48 12 = some ⟨-152958450455788661672803531575946588,312901301426006533322578667861371982⟩ := by decide +kernel
theorem chunk040_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 60 12 = some ⟨35691231771895626957858255240424650,121922864960955861334795383689172429⟩ := by decide +kernel

theorem row040 : row 40 = some (R 40) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk040_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 48 12 12 chunk040_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 36 12 24 chunk040_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 24 12 36 chunk040_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 12 12 48 chunk040_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 40 0 12 60 chunk040_00 h01
  exact h00
theorem chunk041_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 0 12 = some ⟨-46317122035377521175980367714839265622,-15468540158155551303430935277027159231⟩ := by decide +kernel
theorem chunk041_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 12 12 = some ⟨-116256895451458897511383190989190721143,-53073056624728852320919766142140990357⟩ := by decide +kernel
theorem chunk041_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 24 12 = some ⟨-69231818983857341704062211570715146811,-29890103185574021094688985191249403603⟩ := by decide +kernel
theorem chunk041_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 36 12 = some ⟨-11320389394724860335743391438977758245,-4010417287394842909754617491671603719⟩ := by decide +kernel
theorem chunk041_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 48 12 = some ⟨-265076385598813556971088892354505852,190957269942431077522103893231315681⟩ := by decide +kernel
theorem chunk041_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 60 12 = some ⟨29796384067924582062817765739059758,105711035243008695738893738772904839⟩ := by decide +kernel

theorem row041 : row 41 = some (R 41) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk041_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 48 12 12 chunk041_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 36 12 24 chunk041_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 24 12 36 chunk041_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 12 12 48 chunk041_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 41 0 12 60 chunk041_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
