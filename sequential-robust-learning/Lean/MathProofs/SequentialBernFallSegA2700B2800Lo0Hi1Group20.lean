import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk040_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 40 0 12 = some ⟨-18808323140892806476564250004957805320,-3157204156887564805890857640390394673⟩ := by decide +kernel
theorem chunk040_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 40 12 12 = some ⟨-78703754986549389583499551806620205015,-27299632160943629452644643082611669807⟩ := by decide +kernel
theorem chunk040_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 40 24 12 = some ⟨-109365687124679048214916078123183731269,-49096267660272662289880180086070789703⟩ := by decide +kernel

theorem row040 : row 40 = some (R 40) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk040_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 40 12 12 12 chunk040_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 40 0 12 24 chunk040_00 h01
  exact h00
theorem chunk041_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 41 0 12 = some ⟨-20450162709134111991481575562806166829,-3964612933523466456253865880516046401⟩ := by decide +kernel
theorem chunk041_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 41 12 12 = some ⟨-85708159160296229746743752248558158139,-31665899510886787614942023408896920325⟩ := by decide +kernel
theorem chunk041_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 41 24 12 = some ⟨-119422001547917159259324392269002412368,-55936060878684147420398979894400798268⟩ := by decide +kernel

theorem row041 : row 41 = some (R 41) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk041_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 41 12 12 12 chunk041_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 41 0 12 24 chunk041_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
