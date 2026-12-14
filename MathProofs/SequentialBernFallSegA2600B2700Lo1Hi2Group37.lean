import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk074_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 74 0 12 = some ⟨-38908293047113611167288410861567473781,-11226154211710358939976900266544245873⟩ := by decide +kernel
theorem chunk074_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 74 12 12 = some ⟨-2742695086307908389028755466887268415,5909111045644916419389068639284005175⟩ := by decide +kernel

theorem row074 : row 74 = some (R 74) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk074_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 74 0 12 12 chunk074_00 h01
  exact h00
theorem chunk075_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 75 0 12 = some ⟨-42862800671248112403823259783073098925,-14104778295822233282822676666635565931⟩ := by decide +kernel
theorem chunk075_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 75 12 12 = some ⟨-4074193274372153202758254187239092026,4683453901670341183026409458117032525⟩ := by decide +kernel

theorem row075 : row 75 = some (R 75) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk075_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 75 0 12 12 chunk075_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
