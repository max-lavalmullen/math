import MathProofs.SequentialBernFallSegA2700B2800Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk078_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 78 0 12 = some ⟨-183916792214707702066516908277546090585,-102980785660812060552260563837275844148⟩ := by decide +kernel
theorem chunk078_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 78 12 12 = some ⟨-78283138147065940743055060442889820783,-40733811154752371622768362262141759209⟩ := by decide +kernel

theorem row078 : row 78 = some (R 78) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk078_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 78 0 12 12 chunk078_00 h01
  exact h00
theorem chunk079_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 79 0 12 = some ⟨-187888615107184217668060296648421334681,-104952755781245839420370421809675496451⟩ := by decide +kernel
theorem chunk079_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 79 12 12 = some ⟨-81797871400357153319298916002319805545,-42529175212701560435878565949260812931⟩ := by decide +kernel

theorem row079 : row 79 = some (R 79) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk079_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 80 24 79 0 12 12 chunk079_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2700B2800Lo1Hi2
