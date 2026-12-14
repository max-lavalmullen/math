import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 0 12 = some ⟨-342127997826036351160662707199679186590,57793333743147775916980550510061974555⟩ := by decide +kernel
theorem chunk030_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 12 12 = some ⟨-572674954603177825980543415493795634975,-108357828482565024927970170081686870817⟩ := by decide +kernel
theorem chunk030_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 24 12 = some ⟨-206883100726716780733005636948453341250,-79136860424866562955422190985612075667⟩ := by decide +kernel
theorem chunk030_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 36 12 = some ⟨-22117161561177308161382012396080614429,-5472323014402102537235401276379023371⟩ := by decide +kernel
theorem chunk030_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 48 12 = some ⟨-290425162247683169529361680561282964,518602837818920773411130531524147079⟩ := by decide +kernel
theorem chunk030_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 60 12 = some ⟨9980887138969615754630616974761822,79337289453104287101127764398975401⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk030_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 48 12 12 chunk030_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 36 12 24 chunk030_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 24 12 36 chunk030_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 12 12 48 chunk030_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 30 0 12 60 chunk030_00 h01
  exact h00
theorem chunk031_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 0 12 = some ⟨-349128611720557043692779303550650178613,83838284341149340391428877404630868441⟩ := by decide +kernel
theorem chunk031_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 12 12 = some ⟨-573967994695154405104265737039329560972,-89368926954212247497657579292465113904⟩ := by decide +kernel
theorem chunk031_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 24 12 = some ⟨-221257493306081026191201518884306564545,-84947948529520052392951018596571294373⟩ := by decide +kernel
theorem chunk031_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 36 12 = some ⟨-24449450254614685194669024817627164592,-6789732337600140919765534167647461407⟩ := by decide +kernel
theorem chunk031_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 48 12 = some ⟨-374657213929201849896656118065983407,389141526104493106237730768437309773⟩ := by decide +kernel
theorem chunk031_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 60 12 = some ⟨9199754291796268080824295063873704,73548688151373809473632368727694892⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk031_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 48 12 12 chunk031_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 36 12 24 chunk031_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 24 12 36 chunk031_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 12 12 48 chunk031_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 31 0 12 60 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
